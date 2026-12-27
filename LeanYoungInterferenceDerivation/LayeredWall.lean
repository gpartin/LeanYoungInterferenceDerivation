/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitSheet
import LeanYoungInterferenceDerivation.SlitLateArrival
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Complex V3.7 layered slit history and raw far-screen observation -/
namespace YoungInterference.LayeredWall

open SlitSheet SlitPlanar Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics
open scoped BigOperators ComplexConjugate

noncomputable section

def embed (q : Point → Cell ℂ) : Field :=
  ⟨fun x => ![(q (view x)).matter, (q (view x)).matterSide, 0],
    fun x => ![(q (view x)).clock, (q (view x)).signal, 0]⟩

def step (h : ℝ) (old now : Point → Cell ℂ) (x : Point) : Cell ℂ :=
  let p := (now x).matter
  let b := (now x).matterSide
  let c := (now x).clock
  let v := (now x).signal
  let g := bondLoad (area ∘ now) x
  let m : ℝ := Complex.normSq p + Complex.normSq b
  let r : ℝ := Complex.normSq c + Complex.normSq v
  let k : ℝ := m + 3*(r-361)^5/19^8
  let s : ℝ := m+r
  ⟨2*p-(old x).matter-(h : ℂ)^2*((s : ℂ)*p-2*conj v*g/361),
   2*b-(old x).matterSide-(h : ℂ)^2*((s : ℂ)*b+2*conj c*g/361),
   2*c-(old x).clock-(h : ℂ)^2*((k : ℂ)*c+2*bondLoad (Cell.clock ∘ now) x+2*conj b*g/361),
   2*v-(old x).signal-(h : ℂ)^2*((k : ℂ)*v+2*bondLoad (Cell.signal ∘ now) x-2*conj p*g/361)⟩

private theorem scalar_load (f : Point → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (f ∘ view) x = bondLoad f (view x) := by
  norm_num [bondLoad, move, view, scalarC19Laplacian, infiniteGeometry,
    c19Coord, c19Weight, Fin.sum_univ_succ, Function.comp_def]
  ring

private theorem vector_load (f g : Point → ℂ) (x : CubicSite) :
    lap (fun y => ![f (view y), g (view y), 0]) x =
      ![bondLoad f (view x), bondLoad g (view x), 0] := by
  funext j
  fin_cases j
  · exact scalar_load f x
  · exact scalar_load g x
  · simp [lap, scalarC19Laplacian]

set_option maxHeartbeats 950000 in
/-- This complex sheet is invariant for the complete V3.7 step. -/
theorem next_is_native (h : ℝ) (a b : Point → Cell ℂ) :
    next h (embed a) (embed b) = embed (step h a b) := by
  have hw (x : CubicSite) : W (embed b) x = ![area (b (view x)),0,0] := by
    funext j
    fin_cases j <;> simp [W, embed, wedge, area]
  have hg (x : CubicSite) : areaLap (embed b) x = ![bondLoad (area ∘ b) (view x),0,0] := by
    change lap (W (embed b)) x = _
    rw [funext hw]
    simpa [bondLoad, Function.comp_def] using vector_load (area ∘ b) (fun _ => 0) x
  have hp (x : CubicSite) : lap (embed b).chi x =
      ![bondLoad (Cell.clock ∘ b) (view x), bondLoad (Cell.signal ∘ b) (view x),0] :=
    vector_load (Cell.clock ∘ b) (Cell.signal ∘ b) x
  unfold next
  conv_rhs => unfold embed
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    rw [advance, gradP, hg]
    fin_cases j <;> simp [embed, step, matterGradient, density, Fin.sum_univ_succ,
      c3Add, c3ScaleReal, adj] <;> ring_nf <;> simp
  · funext x j
    rw [advance, gradC, hg, hp]
    fin_cases j <;> simp [embed, step, regulatorGradient, density, Fin.sum_univ_succ,
      c3Add, c3ScaleReal, adj] <;> ring_nf <;> simp

def history (h : ℝ) (old now : Point → Cell ℂ) : ℕ → Point → Cell ℂ
  | 0 => old
  | 1 => now
  | n+2 => step h (history h old now n) (history h old now (n+1))

theorem history_is_native (h : ℝ) (a b : Point → Cell ℂ) (n : ℕ) :
    evolve h (embed a) (embed b) n = embed (history h a b n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [evolve, history, h₀, h₁, next_is_native]

def baseline (x : Point) : ℤ := (x.1 + 112) % 224 - 112

def depth (x : Point) : ℤ := x.2 % 390

def inLayer (z : ℤ) : Prop := z = 60 ∨ z = 65 ∨ z = 70

def leftHole (y : ℤ) : Prop := |y+12| ≤ 5

def rightHole (y : ℤ) : Prop := |y-12| ≤ 5

open Classical in
def matterAt (l r : Bool) (x : Point) : ℝ :=
  if inLayer (depth x) ∧
    ¬ ((l = true ∧ leftHole (baseline x)) ∨ (r = true ∧ rightHole (baseline x))) then 22 else 0

def h : ℝ := 1/128

def carrierNumber : ℝ := 2 * Real.pi / 9

def carrierFrequency : ℝ :=
  2 * Real.arcsin (h * Real.sqrt (24*(1 - Real.cos carrierNumber))/2) / h

def carrierSpeed : ℝ := 12*h*Real.sin carrierNumber / Real.sin (carrierFrequency*h)

def incident (t : ℝ) (z : ℤ) : ℝ :=
  let d := (z : ℝ) - 31 - carrierSpeed*t
  if z < 60 then (1/20) * (max (1-(d/19)^2) 0)^4 * Real.cos (carrierNumber*d) else 0

def rotationReal (matter radius : ℝ) : ℝ := 1 - h^2*(matter^2+radius^2)/2

def priorPhase (matter radius : ℝ) : ℂ :=
  ⟨rotationReal matter radius, -Real.sqrt (1-(rotationReal matter radius)^2)⟩

def start (l r previous : Bool) (radius : Point → ℝ) (x : Point) : Cell ℂ :=
  let p := matterAt l r x
  ⟨(p : ℂ) * (if previous then priorPhase p (radius x) else 1), 0, (radius x : ℂ),
    (incident (if previous then -h else 0) (depth x) : ℂ)⟩

/-- Both launches have zero transverse data on and beyond the first plane. -/
theorem downstream_seed_zero (l r previous : Bool) (radius : Point → ℝ) (x : Point)
    (hx : 60 ≤ depth x) : (start l r previous radius x).signal = 0 := by
  simp [start, incident, not_lt.mpr hx]

def flight (l r : Bool) (radius : Point → ℝ) (n : ℕ) : Point → Cell ℂ :=
  history h (start l r true radius) (start l r false radius) n

theorem flight_is_native (l r : Bool) (radius : Point → ℝ) (n : ℕ) :
    evolve h (embed (start l r true radius)) (embed (start l r false radius)) n =
      embed (flight l r radius n) :=
  history_is_native _ _ _ _

def arrival (y : ℤ) : ℝ := (39 + Real.sqrt (100^2 + (y : ℝ)^2))/carrierSpeed

def window (y : ℤ) (t : ℝ) : ℝ := (max (1-((t-arrival y)/7)^2) 0)^2

/-- Direct carrier detector. Only the chosen trajectory enters the sum. -/
@[irreducible] def rawScreen (l r : Bool) (radius : Point → ℝ) (y : ℤ) : ℂ :=
  (h : ℂ) * ∑ n ∈ Finset.range 7016, (window y (n*h) : ℂ) *
    (phasor (carrierFrequency*(n*h)) * (flight l r radius (n+1) (y,170)).signal)

theorem raw_screen_is_native (l r : Bool) (radius : Point → ℝ) (y : ℤ) :
    rawScreen l r radius y =
      (h : ℂ) * ∑ n ∈ Finset.range 7016, (window y (n*h) : ℂ) *
        (phasor (carrierFrequency*(n*h)) *
          (evolve h (embed (start l r true radius)) (embed (start l r false radius))
            (n+1)).chi ![y,0,170] 1) := by
  unfold rawScreen
  simp only [flight_is_native]
  simp [embed, view]


/-- Power from the one both-open history, normalized by single-opening powers. -/
def normalizedPower (both left right : ℂ) : ℝ :=
  Complex.normSq both / (Complex.normSq left + Complex.normSq right)

def phaseResidual (left right : ℂ) (θ : ℝ) : ℝ :=
  |2*(left * conj right).re - (Complex.normSq left + Complex.normSq right)*Real.cos θ|

theorem direct_young_error (both left right : ℂ) (θ : ℝ)
    (hd : 0 < Complex.normSq left + Complex.normSq right) :
    |normalizedPower both left right - (1 + Real.cos θ)| ≤
      (‖both - (left+right)‖*(2*‖left+right‖ + ‖both - (left+right)‖) +
        phaseResidual left right θ) / (Complex.normSq left + Complex.normSq right) := by
  let d := Complex.normSq left + Complex.normSq right
  have hnorm : Complex.normSq (left+right) = d + 2*(left * conj right).re := by
    simp only [d, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hpert := LocalDetector.intensity_error both (left+right) _ (norm_nonneg _) le_rfl
  have hs : Complex.normSq both - d*(1 + Real.cos θ) =
      (Complex.normSq both - Complex.normSq (left+right)) +
        (2*(left*conj right).re - d*Real.cos θ) := by rw [hnorm]; ring
  change |Complex.normSq both/d - (1 + Real.cos θ)| ≤ _
  rw [div_sub' (ne_of_gt hd), abs_div, abs_of_pos hd, hs]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_add_le _ _).trans (add_le_add hpert le_rfl)

set_option maxRecDepth 4096 in
/-- The phase is a comparison computed after the three direct histories. -/
theorem flight_young_error (both left right : Point → ℝ) (y : ℤ) (θ : ℝ)
    (hd : 0 < Complex.normSq (rawScreen true false left y) +
      Complex.normSq (rawScreen false true right y)) :
    let b := rawScreen true true both y
    let l := rawScreen true false left y
    let r := rawScreen false true right y
    |normalizedPower b l r - (1 + Real.cos θ)| ≤
      (‖b-(l+r)‖*(2*‖l+r‖+‖b-(l+r)‖) + phaseResidual l r θ) /
        (Complex.normSq l + Complex.normSq r) :=
  direct_young_error _ _ _ _ hd

/-- The scalar force-balance equation includes the aperture-edge C19 spring. -/
def Balanced (l r : Bool) (radius : Point → ℝ) : Prop :=
  ∀ x, (matterAt l r x ^ 2 + 3*((radius x)^2-361)^5/19^8)*radius x +
    2*bondLoad radius x = 0

def darkLayer (l r : Bool) (radius : Point → ℝ) (t : ℕ) (x : Point) : Cell ℂ :=
  ⟨(matterAt l r x : ℂ) * (priorPhase (matterAt l r x) (radius x))^t,
    0, (radius x : ℂ), 0⟩

private theorem normSq_prior (p q : ℝ)
    (hb : (rotationReal p q)^2 ≤ 1) : Complex.normSq (priorPhase p q) = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hb)
  simp only [priorPhase, Complex.normSq_apply]
  nlinarith

private theorem prior_recurrence (p q : ℝ) (hb : (rotationReal p q)^2 ≤ 1) (t : ℕ) :
    (priorPhase p q)^(t+2) =
      (2*(rotationReal p q : ℂ))*(priorPhase p q)^(t+1) - (priorPhase p q)^t := by
  generalize hz : priorPhase p q = z
  have hprod : z * conj z = 1 := by
    rw [← hz, Complex.mul_conj, normSq_prior p q hb]
    norm_num
  have hsum : z + conj z = 2*(rotationReal p q : ℂ) := by
    rw [← hz]
    apply Complex.ext
    · simp [priorPhase, Complex.mul_re]
      ring
    · simp [priorPhase, Complex.mul_im]
  rw [← hsum, pow_succ z (t+1), pow_succ z t]
  linear_combination -(z^t)*hprod

private theorem cast_bond (f : Point → ℝ) (x : Point) :
    bondLoad (fun y => (f y : ℂ)) x = ((bondLoad f x : ℝ) : ℂ) := by
  simp [bondLoad]

/-- The dark material rotates with live matter and constant axial χ when
the full axial spring balances the local force. The same update evolves the
illuminated history. -/
theorem dark_step (l r : Bool) (radius : Point → ℝ) (hb : Balanced l r radius)
    (hz : ∀ x, (rotationReal (matterAt l r x) (radius x))^2 ≤ 1) (t : ℕ) :
    step h (darkLayer l r radius t) (darkLayer l r radius (t+1)) =
      darkLayer l r radius (t+2) := by
  funext x
  have hg : bondLoad (area ∘ darkLayer l r radius (t+1)) x = 0 := by
    simp [darkLayer, bondLoad, area]
  have hc : bondLoad (Cell.clock ∘ darkLayer l r radius (t+1)) x = ((bondLoad radius x : ℝ) : ℂ) :=
    cast_bond radius x
  have hv : bondLoad (Cell.signal ∘ darkLayer l r radius (t+1)) x = 0 := by
    simp [darkLayer, bondLoad]
  have hp := normSq_prior (matterAt l r x) (radius x) (hz x)
  have hr := prior_recurrence (matterAt l r x) (radius x) (hz x) t
  have hn : Complex.normSq ((matterAt l r x : ℂ) *
      (priorPhase (matterAt l r x) (radius x))^(t+1)) = (matterAt l r x)^2 := by
    rw [map_mul, map_pow, hp, one_pow, mul_one, Complex.normSq_ofReal, pow_two]
  have he := congrArg Complex.ofReal (hb x)
  push_cast at he
  unfold step
  dsimp only
  rw [hg,hc,hv]
  simp only [darkLayer, hn, Complex.normSq_zero, add_zero, sub_zero, mul_zero, zero_div,
    Complex.normSq_ofReal]
  congr 1
  · rw [hr]
    unfold rotationReal
    push_cast
    ring
  · push_cast
    linear_combination -(h : ℂ)^2 * he

end
end YoungInterference.LayeredWall
