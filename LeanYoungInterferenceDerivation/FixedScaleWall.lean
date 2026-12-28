/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredFlightBudget
import C19Core.Extensions.CoarseGraining.AreaConvergence

/-! # Fixed-geometry refinement of the live both-open layered wall -/
namespace YoungInterference.FixedScaleWall

open SlitSheet SlitPlanar LayeredWall
open scoped Topology
open Filter

noncomputable section

abbrev Factor := ℕ+

def wrap (s : Factor) (x : Point) : Point :=
  (x.1 % (224*(s : ℤ)), x.2 % (390*(s : ℤ)))

def transverse (s : Factor) (x : Point) : ℤ :=
  (x.1+112*(s : ℤ)) % (224*(s : ℤ)) - 112*(s : ℤ)

def filledLayer (s : Factor) (z plane : ℤ) : Prop :=
  -(s : ℤ) ≤ 2*(z-plane*(s : ℤ)) ∧ 2*(z-plane*(s : ℤ)) < (s : ℤ)

def hole (s : Factor) (center y : ℤ) : Prop :=
  2*|y-center*(s : ℤ)| < 11*(s : ℤ)

open Classical in
def matter (s : Factor) (x : Point) : ℝ :=
  let z := (wrap s x).2
  let y := transverse s x
  if (filledLayer s z 60 ∨ filledLayer s z 65 ∨ filledLayer s z 70) ∧
    ¬ (hole s (-12) y ∨ hole s 12 y) then 22 else 0

theorem wrap_move (s : Factor) (x : Point) (a b : ℤ) :
    wrap s (move (wrap s x) a b) = wrap s (move x a b) := by
  simp [wrap, move, Int.emod_add_emod]

theorem wrap_idempotent (s : Factor) (x : Point) : wrap s (wrap s x) = wrap s x := by
  simp [wrap]

theorem matter_periodic (s : Factor) (x : Point) : matter s (wrap s x) = matter s x := by
  have h := congrArg Prod.fst (wrap_move s x (112*(s : ℤ)) 0)
  have ht : transverse s (wrap s x) = transverse s x :=
    congrArg (fun y : ℤ => y-112*(s : ℤ)) h
  unfold matter
  dsimp only
  rw [wrap_idempotent, ht]

def AxiallyBalanced (s : Factor) (c : Point → ℝ) : Prop :=
  ∀ x, (matter s x^2 + LayeredWellProduct.well ((c x)^2))*c x + 2*bondLoad c x = 0

theorem exists_equilibrium (s : Factor) :
    ∃ c : Point → ℝ, (∀ x, 7 ≤ c x ∧ c x ≤ 19) ∧
      (∀ x, c (wrap s x) = c x) ∧ AxiallyBalanced s c := by
  have hp (x : Point) : matter s x ∈ Set.Icc 0 22 := by
    unfold matter
    dsimp only
    split <;> norm_num
  exact LayeredWall.exists_periodic_axial_balance (wrap s) (wrap_move s) (wrap_idempotent s)
    (matter s) hp (matter_periodic s)

def spatialPitch (s : Factor) : ℝ := 1/(s : ℝ)
theorem pitch_tendsTo_zero :
    Tendsto (fun n : ℕ => spatialPitch n.succPNat) atTop (𝓝 0) := by
  simpa only [spatialPitch, Nat.succPNat_coe, Nat.cast_succ] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def waveNumber (s : Factor) : ℝ := carrierNumber*spatialPitch s
def waveAngle (s : Factor) : ℝ :=
  2*Real.arcsin (h*Real.sqrt (24*(1-Real.cos (waveNumber s)))/2)
def groupSpeed (s : Factor) : ℝ := 12*h*Real.sin (waveNumber s)/Real.sin (waveAngle s)

/-- The same transverse separation has the same length in carrier
wavelengths. There are no inserted outgoing-plane amplitudes. -/
theorem separation_in_carrier_units (s : Factor) :
    waveNumber s*(24*(s : ℝ)) = carrierNumber*24 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  unfold waveNumber spatialPitch
  field_simp

def seed (s : Factor) (t z : ℝ) : ℝ :=
  let d := z-31*(s : ℝ)-groupSpeed s*t
  if z < 60*(s : ℝ) then (1/20)*(max (1-(d/(19*(s : ℝ)))^2) 0)^4*
    Real.cos (waveNumber s*d) else 0

def start (s : Factor) (c : Point → ℝ) (previous : Bool) (x : Point) : Cell ℂ :=
  let p := matter s x
  ⟨(p : ℂ)*(if previous then priorPhase p (c x) else 1), 0, (c x : ℂ),
    (seed s (if previous then -h else 0) ((wrap s x).2 : ℝ) : ℂ)⟩

def flight (s : Factor) (c : Point → ℝ) (n : ℕ) : Point → Cell ℂ :=
  history h (start s c true) (start s c false) n

theorem no_outgoing_seed (s : Factor) (c : Point → ℝ) (previous : Bool)
    (x : Point) (hx : 60*(s : ℤ) ≤ (wrap s x).2) :
    (start s c previous x).signal = 0 := by
  have hreal : 60*(s : ℝ) ≤ ((wrap s x).2 : ℝ) := by exact_mod_cast hx
  simp [start, seed, not_lt.mpr hreal]

theorem flight_is_native (s : Factor) (c : Point → ℝ) (n : ℕ) :
    LeanEinstein.Stage1.InfiniteDynamics.evolve h (embed (start s c true))
      (embed (start s c false)) n = embed (flight s c n) :=
  history_is_native _ _ _ _

/-- The center of the open beam and the depth of the screen stay fixed
in the dimensionless phase coordinates of the incident carrier. -/
theorem fixed_depth_and_screen (s : Factor) :
    (31*(s : ℝ))*spatialPitch s = 31 ∧
    (170*(s : ℝ))*spatialPitch s = 170 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  constructor <;> unfold spatialPitch <;> field_simp

/-- A finite transverse displacement on top of the uniform axial
vacuum produces an on-site force even before any wall interaction. -/
theorem launch_restoring_term_at_vacuum (a : ℝ) :
    LayeredWellProduct.well
      (LayeredWellProduct.density (19 : ℂ) (a : ℂ))*a = 3*a^11/19^8 := by
  norm_num [LayeredWellProduct.well, LayeredWellProduct.density, Complex.normSq_ofReal]
  ring

def densityPreservingStart (s : Factor) (c : Point → ℝ) (previous : Bool) (x : Point) : Cell ℂ :=
  let a := start s c previous x
  { a with clock := (Real.sqrt ((c x)^2-Complex.normSq a.signal) : ℂ) }

theorem seed_amplitude_bound (s : Factor) (t z : ℝ) : |seed s t z| ≤ 1/20 := by
  unfold seed
  split_ifs with hz
  · let d := z-31*(s : ℝ)-groupSpeed s*t
    let env := max (1-(d/(19*(s : ℝ)))^2) 0
    change |(1/20)*env^4*Real.cos (waveNumber s*d)| ≤ 1/20
    have h0 : 0 ≤ env := le_max_right _ _
    have h1 : env ≤ 1 := max_le (by linarith [sq_nonneg (d/(19*(s : ℝ)))]) zero_le_one
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/20),
      abs_of_nonneg (pow_nonneg h0 _)]
    have henv : env^4 ≤ 1 := by
      simpa using pow_le_pow_left₀ h0 h1 4
    calc
      _ ≤ ((1/20:ℝ)*1)*1 := by
        gcongr
        exact Real.abs_cos_le_one _
      _ = _ := by ring
  · norm_num

/-- A density-preserving single-packet preparation cancels the launch
density increment without supplying a second incoming or outgoing field. -/
theorem densityPreservingStart_density (s : Factor) (c : Point → ℝ) (previous : Bool)
    (x : Point) (hc : 7 ≤ c x) :
    let a := densityPreservingStart s c previous x
    LayeredWellProduct.density a.clock a.signal = (c x)^2 := by
  dsimp only
  have hs : Complex.normSq (start s c previous x).signal ≤ (1/20:ℝ)^2 := by
    unfold start
    dsimp only
    rw [Complex.normSq_ofReal]
    have ha := pow_le_pow_left₀ (abs_nonneg _) (seed_amplitude_bound s
      (if previous then -h else 0) ((wrap s x).2 : ℝ)) 2
    rw [sq_abs] at ha
    simpa only [pow_two] using ha
  have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hc 2
  have hnon : 0 ≤ (c x)^2-Complex.normSq (start s c previous x).signal := by linarith
  unfold densityPreservingStart LayeredWellProduct.density
  dsimp only
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hnon]
  ring

theorem densityPreservingStart_keeps_wall (s : Factor) (c : Point → ℝ) (previous : Bool)
    (x : Point) (hc : 0 ≤ c x) (hx : 60*(s : ℤ) ≤ (wrap s x).2) :
    densityPreservingStart s c previous x = start s c previous x := by
  simp only [densityPreservingStart, no_outgoing_seed s c previous x hx,
    Complex.normSq_zero, sub_zero, Real.sqrt_sq hc]
  have hk : (start s c previous x).clock = (c x : ℂ) := rfl
  rw [← hk, ← no_outgoing_seed s c previous x hx]

private theorem radial_density_bounds (c : ℝ) (hlo : 7 ≤ c) (hhi : c ≤ 19) :
    |c^2-361| ≤ 312 := by
  rw [abs_le]
  have hmin := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hlo 2
  have hmax := pow_le_pow_left₀ (by linarith : 0 ≤ c) hhi 2
  constructor <;> linarith

private theorem radial_work_lipschitz (a b : ℝ) (ha : a ∈ Set.Icc 7 19)
    (hb : b ∈ Set.Icc 7 19) :
    |LayeredWellProduct.well (a^2)*a - LayeredWellProduct.well (b^2)*b| ≤ 7050*|a-b| := by
  have hₐ := radial_density_bounds a ha.1 ha.2
  have hᵦ := radial_density_bounds b hb.1 hb.2
  have hsum : |a+b| ≤ 38 := by rw [abs_of_nonneg (by linarith [ha.1, hb.1])]; linarith [ha.2, hb.2]
  have hd : |a^2-b^2| ≤ 38*|a-b| := by
    rw [show a^2-b^2 = (a+b)*(a-b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hdw := (LayeredFlightBudget.well_diff _ _ hₐ hᵦ).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hwa := LayeredFlightBudget.well_bound _ hₐ
  let f := LayeredWellProduct.well (a^2)
  let g := LayeredWellProduct.well (b^2)
  change |f*a-g*b| ≤ _
  rw [show f*a-g*b = f*(a-b)+(f-g)*b by ring]
  refine (abs_add_le _ _).trans ?_
  have hb0 : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 7).trans hb.1
  rw [abs_mul f (a-b), abs_mul (f-g) b, abs_of_nonneg hb0]
  have h₁ := mul_le_mul_of_nonneg_right hwa (abs_nonneg (a-b))
  have h₂ := mul_le_mul hdw hb.2 (by linarith [hb.1]) (by positivity)
  change |f| * |a-b| ≤ 550 * |a-b| at h₁
  change |f-g| * b ≤ (9*(38 * |a-b|))*19 at h₂
  linarith only [h₁, h₂, abs_nonneg (a-b)]

/-- At a material-vacuum edge, a positive axial profile cannot have
both a vanishing neighbor jump and vanishing C19 loads on both sides.
The inequality follows from the exact native startup balance. -/
theorem edge_load_or_jump (s : Factor) (c : Point → ℝ)
    (hc : ∀ x, c x ∈ Set.Icc 7 19) (hb : AxiallyBalanced s c)
    (x y : Point) (hx : matter s x = 22) (hy : matter s y = 0) :
    3388 ≤ 2*(|bondLoad c x|+|bondLoad c y|)+7050*|c x-c y| := by
  have hx' := hb x
  have hy' := hb y
  rw [hx] at hx'
  rw [hy] at hy'
  have he : 484*c x =
      2*bondLoad c y-2*bondLoad c x-
        (LayeredWellProduct.well ((c x)^2)*c x-LayeredWellProduct.well ((c y)^2)*c y) := by
    norm_num at hx' hy'
    linarith
  have hsub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have ht := hsub (2*bondLoad c y) (2*bondLoad c x)
  have hlt := hsub (2*bondLoad c y-2*bondLoad c x)
    (LayeredWellProduct.well ((c x)^2)*c x-LayeredWellProduct.well ((c y)^2)*c y)
  rw [← he, abs_of_nonneg (by linarith [(hc x).1])] at hlt
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
  linarith only [ht, hlt, radial_work_lipschitz _ _ (hc x) (hc y), (hc x).1]

/-- An interface sequence cannot meet a uniform smooth-field limit
that makes each of the two spring samples and the neighbor jump vanish. -/
theorem no_vanishing_edge (s : ℕ → Factor) (c : ℕ → Point → ℝ) (x y : ℕ → Point)
    (hc : ∀ n i, c n i ∈ Set.Icc 7 19) (hb : ∀ n, AxiallyBalanced (s n) (c n))
    (hx : ∀ n, matter (s n) (x n) = 22) (hy : ∀ n, matter (s n) (y n) = 0)
    (hL : Tendsto (fun n => bondLoad (c n) (x n)) atTop (𝓝 0))
    (hR : Tendsto (fun n => bondLoad (c n) (y n)) atTop (𝓝 0))
    (hjump : Tendsto (fun n => c n (x n)-c n (y n)) atTop (𝓝 0)) : False := by
  have hlim : Tendsto (fun n => 2*(|bondLoad (c n) (x n)|+|bondLoad (c n) (y n)|)+
      7050*|c n (x n)-c n (y n)|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hL.abs.add hR.abs)).add
      (tendsto_const_nhds.mul hjump.abs)
  have hbound : (3388:ℝ) ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall
      (fun n => edge_load_or_jump _ _ (hc n) (hb n) _ _ (hx n) (hy n)))
  norm_num at hbound

def frontEdge (s : Factor) : Point := (0, 60*(s : ℤ)-(s : ℤ)/2)
def upstreamNeighbor (s : Factor) : Point := move (frontEdge s) 0 (-1)

/-- These cells straddle the actual first material layer in the
midline between the two openings at every resolution. -/
theorem front_edge_material (s : Factor) :
    matter s (frontEdge s) = 22 ∧ matter s (upstreamNeighbor s) = 0 := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hz : ∀ z : ℤ, 0 ≤ z → z < 390*(s : ℤ) → (wrap s (0,z)).2 = z := by
    intro z h0 h1
    exact Int.emod_eq_of_lt h0 h1
  have hy (z : ℤ) : transverse s (0,z) = 0 := by
    unfold transverse
    simp only [zero_add]
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ 112*(s : ℤ))
      (by omega : 112*(s : ℤ) < 224*(s : ℤ)), sub_self]
  have hout : ¬ (hole s (-12) 0 ∨ hole s 12 0) := by
    unfold hole
    rw [abs_of_nonneg (by omega : 0 ≤ 0-(-12)*(s : ℤ)),
      abs_of_nonpos (by omega : 0-12*(s : ℤ) ≤ 0)]
    omega
  let p := 60*(s : ℤ)-(s : ℤ)/2
  change matter s (0,p) = 22 ∧ matter s (0,p-1) = 0
  unfold matter
  rw [hy, hy, hz p (by dsimp [p]; omega) (by dsimp [p]; omega),
    hz (p-1) (by dsimp [p]; omega) (by dsimp [p]; omega)]
  have hyes : filledLayer s p 60 := by unfold filledLayer p; omega
  have hno : ¬ (filledLayer s (p-1) 60 ∨ filledLayer s (p-1) 65 ∨ filledLayer s (p-1) 70) := by
    unfold filledLayer p
    omega
  simp [hout, hyes, hno]

theorem sharp_front_has_interface_term (s : Factor) (c : Point → ℝ)
    (hc : ∀ x, c x ∈ Set.Icc 7 19) (hb : AxiallyBalanced s c) :
    3388 ≤ 2*(|bondLoad c (frontEdge s)|+|bondLoad c (upstreamNeighbor s)|)+
      7050*|c (frontEdge s)-c (upstreamNeighbor s)| :=
  edge_load_or_jump s c hc hb _ _ (front_edge_material s).1 (front_edge_material s).2

end
end YoungInterference.FixedScaleWall
