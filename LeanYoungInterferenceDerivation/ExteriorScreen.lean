/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.FixedScaleScreen

/-! # Exact causal exterior response of the single live-wall history -/
namespace YoungInterference.ExteriorScreen

open SlitPlanar SlitSheet FixedScaleScreen
open scoped BigOperators ComplexConjugate Topology
open Filter

noncomputable section

abbrev Layer := Point → ℂ
abbrev Source := ℕ → Layer
abbrev Phase := Layer × Layer

def restricted (mask f : Layer) : Layer := fun x => mask x*f x

def spring (mask : Layer) (f : Layer) : Layer :=
  restricted mask (bondLoad f)

def boundary (mask f : Layer) : Layer :=
  fun x => 2*mask x*(bondLoad (restricted mask f) x-bondLoad f x)

def neighborTrace (mask f : Layer) (x : Point) (a b : ℤ) : ℂ :=
  (1-mask (move x a b))*f (move x a b)

/-- Only bonds crossing the cut supply interface data. The second face
of a periodic exterior is included by the same local expression. -/
theorem boundary_from_neighbors (mask f : Layer) (x : Point)
    (hx : mask x*(mask x-1) = 0) :
    boundary mask f x = 2*mask x*
      (4*(neighborTrace mask f x (-1) 0+neighborTrace mask f x 1 0+
        neighborTrace mask f x 0 (-1)+neighborTrace mask f x 0 1) +
        (neighborTrace mask f x (-1) (-1)+neighborTrace mask f x (-1) 1+
          neighborTrace mask f x 1 (-1)+neighborTrace mask f x 1 1)) := by
  unfold boundary neighborTrace bondLoad restricted
  linear_combination 40*f x*hx

def matterLoad (q : Point → Cell ℂ) : Layer := fun x =>
  -(LayeredWellProduct.density (q x).matter (q x).matterSide : ℂ)*(q x).signal

def wellLoad (q : Point → Cell ℂ) : Layer := fun x =>
  -(LayeredWellProduct.well
      (LayeredWellProduct.density (q x).clock (q x).signal) : ℂ)*(q x).signal

def areaLoad (q : Point → Cell ℂ) : Layer := fun x =>
  2*conj (q x).matter*bondLoad (area ∘ q) x/361

def freeLayer (mask : Layer) : Layer →ₗ[ℂ] Layer where
  toFun f := fun x => 2*f x-(LayeredWall.h : ℂ)^2*2*spring mask f x
  map_add' f g := by
    funext x
    simp only [spring, restricted, bondLoad, Pi.add_apply]
    ring
  map_smul' a f := by
    funext x
    simp only [spring, restricted, bondLoad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def shift (mask : Layer) : Module.End ℂ Phase :=
  (LinearMap.snd ℂ Layer Layer).prod
    ((freeLayer mask).comp (LinearMap.snd ℂ Layer Layer)-LinearMap.fst ℂ Layer Layer)

@[simp] theorem shift_apply (mask : Layer) (p q : Layer) :
    shift mask (p,q) = (q,freeLayer mask q-p) := rfl

def kick (f : Layer) : Phase :=
  (0, (LayeredWall.h : ℂ)^2 • f)

private theorem kick_add (f g : Layer) : kick (f+g) = kick f+kick g := by
  simp [kick, smul_add]

section CausalSum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Causal impulse superposition. At layer n the summation uses
only the n preceding drives. -/
def causalSum (A : Module.End ℂ V) (f : ℕ → V) (n : ℕ) : V :=
  ∑ j ∈ Finset.range n, (A^(n-(j+1))) (f j)

theorem causalSum_succ (A : Module.End ℂ V) (f : ℕ → V) (n : ℕ) :
    causalSum A f (n+1) = A (causalSum A f n)+f n := by
  unfold causalSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_apply_eq_self, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show n+1-(j+1) = n-(j+1)+1 by omega, pow_succ', mul_apply_eq_comp]

theorem causalSum_add (A : Module.End ℂ V) (f g : ℕ → V) (n : ℕ) :
    causalSum A (fun j => f j+g j) n = causalSum A f n+causalSum A g n := by
  simp only [causalSum, map_add, Finset.sum_add_distrib]

/-- Zero-data forced evolution is uniquely represented by the causal
sum. The input may be evaluated on an independently proved live history. -/
theorem causalSum_of_step (A : Module.End ℂ V) (u f : ℕ → V)
    (h0 : u 0 = 0) (hstep : ∀ n, u (n+1) = A (u n)+f n) (n : ℕ) :
    u n = causalSum A f n := by
  induction n with
  | zero => simpa [causalSum] using h0
  | succ n ih => rw [hstep, causalSum_succ, ih]

end CausalSum

def response (mask : Layer) (source : Source) (n : ℕ) : Layer :=
  (causalSum (shift mask) (fun j => kick (source j)) n).2

theorem response_add (mask : Layer) (a b : Source) (n : ℕ) :
    response mask (a+b) n = response mask a n+response mask b n := by
  simp only [response, Pi.add_apply, kick_add, causalSum_add, Prod.snd_add]

theorem first_response (mask : Layer) (f : Source) :
    response mask f 1 = (LayeredWall.h : ℂ)^2 • f 0 := by
  simp [response, causalSum, kick]

def liveLayer (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) :=
  FixedScaleWall.flight s c n

def signal (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Layer :=
  Cell.signal ∘ liveLayer s c n

theorem native_signal_step (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) (x : Point) :
    signal s c (n+2) x = 2*signal s c (n+1) x-signal s c n x+
      (LayeredWall.h : ℂ)^2*(-2*bondLoad (signal s c (n+1)) x +
        matterLoad (liveLayer s c (n+1)) x+wellLoad (liveLayer s c (n+1)) x+
        areaLoad (liveLayer s c (n+1)) x) := by
  change (LayeredWall.step LayeredWall.h (liveLayer s c n) (liveLayer s c (n+1)) x).signal = _
  simp only [LayeredWall.step, signal, matterLoad, wellLoad, areaLoad,
    LayeredWellProduct.density, LayeredWellProduct.well, Function.comp_apply, Complex.ofReal_add]
  ring

def interfaceSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n => boundary mask (signal s c (n+1))

def matterSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n => restricted mask (matterLoad (liveLayer s c (n+1)))

def wellSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n => restricted mask (wellLoad (liveLayer s c (n+1)))

def areaSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n => restricted mask (areaLoad (liveLayer s c (n+1)))

def sources (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  interfaceSource mask s c+matterSource mask s c+wellSource mask s c+areaSource mask s c

def exteriorPhase (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Phase :=
  (restricted mask (signal s c n), restricted mask (signal s c (n+1)))

/-- This is the exact projected native evolution after restricting the
observed signal. No field in the underlying live history is restricted. -/
theorem exact_exterior_step (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (n : ℕ) :
    exteriorPhase mask s c (n+1) =
      shift mask (exteriorPhase mask s c n)+kick (sources mask s c n) := by
  apply Prod.ext
  · simp [exteriorPhase, kick]
  · funext x
    simp only [exteriorPhase, shift_apply, kick, sources, interfaceSource, matterSource,
      wellSource, areaSource, Prod.snd_add, freeLayer, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, boundary, spring, restricted]
    rw [native_signal_step]
    ring

def depthMask (s : FixedScaleWall.Factor) (cut : ℤ) (x : Point) : ℂ :=
  if cut*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2 then 1 else 0

theorem exterior_mask_binary (s : FixedScaleWall.Factor) (cut : ℤ) (x : Point) :
    depthMask s cut x*(depthMask s cut x-1) = 0 := by
  unfold depthMask
  split <;> norm_num

theorem exterior_starts_empty (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (cut : ℤ) (hcut : 60 ≤ cut) :
    exteriorPhase (depthMask s cut) s c 0 = 0 := by
  have hzero (previous : Bool) (x : Point) :
      depthMask s cut x*(FixedScaleWall.start s c previous x).signal = 0 := by
    unfold depthMask
    split
    · rename_i hx
      have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
      have hy := (mul_le_mul_of_nonneg_right hcut hs.le).trans hx
      rw [FixedScaleWall.no_outgoing_seed s c previous x hy, mul_zero]
    · simp
  exact Prod.ext (funext (hzero true)) (funext (hzero false))

/-- The application to the original both-open one-packet history has
zero exterior initial data. All of the retarded input comes from that history. -/
theorem exact_exterior_response (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (cut : ℤ) (hcut : 60 ≤ cut) (n : ℕ) :
    restricted (depthMask s cut) (signal s c (n+1)) =
      response (depthMask s cut) (sources (depthMask s cut) s c) n := by
  exact congrArg Prod.snd
    (causalSum_of_step (shift (depthMask s cut)) (exteriorPhase (depthMask s cut) s c)
      (fun j => kick (sources (depthMask s cut) s c j)) (exterior_starts_empty s c cut hcut)
      (exact_exterior_step (depthMask s cut) s c) n)

def detectorSites (s : FixedScaleWall.Factor) (y : ℤ) : Finset Point :=
  (Finset.Icc (-((s : ℤ)/2)) ((s : ℤ)/2)).image fun i =>
    (y*(s : ℤ)+i, 170*(s : ℤ))

def detectorEvents (s : FixedScaleWall.Factor) (y : ℤ) : Finset (ℕ × Point) :=
  (Finset.range (7015*(s : ℕ)+1)).product (detectorSites s y)

/-- The raw detector integrates the complex carrier, and averages a
centered footprint of width one in the incident carrier chart. -/
def detectorWeight (s : FixedScaleWall.Factor) (y : ℤ) (e : ℕ × Point) : ℂ :=
  let t := (e.1 : ℝ)*LayeredWall.h
  let d := (39*(s : ℝ)+Real.sqrt ((100*(s : ℝ))^2+(e.2.1 : ℝ)^2))/
    FixedScaleWall.groupSpeed s
  let window := (max (1-((t-d)/(7*(s : ℝ)))^2) 0)^2
  let edge : ℝ := if 2*|e.2.1-y*(s : ℤ)| = (s : ℤ) then 1/2 else 1
  (LayeredWall.h/((s : ℝ)^2)*window*edge : ℝ)*
    phasor (FixedScaleWall.waveAngle s*(e.1 : ℝ))

def rawScreen (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℂ :=
  coarseRecord s c (detectorEvents s y) (detectorWeight s y)

theorem fixed_measured_distance (s : FixedScaleWall.Factor) (y : ℤ)
    (e : ℕ × Point) (he : e ∈ detectorEvents s y) :
    ((e.2.2 : ℝ)-70*(s : ℝ))*FixedScaleWall.spatialPitch s = 100 := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_product.mp he).2
  have hdepth : (e.2.2 : ℝ) = 170*(s : ℝ) := by exact_mod_cast (congrArg Prod.snd hi).symm
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  rw [hdepth, FixedScaleWall.spatialPitch]
  field_simp
  ring

/-- One full phase cycle of the incident carrier is the ruler unit. -/
theorem fixed_distance_in_wavelengths (s : FixedScaleWall.Factor) (y : ℤ)
    (e : ℕ × Point) (he : e ∈ detectorEvents s y) :
    ((e.2.2 : ℝ)-70*(s : ℝ))*FixedScaleWall.waveNumber s/(2*Real.pi) = 100/9 := by
  calc
    _ = LayeredWall.carrierNumber*
        (((e.2.2 : ℝ)-70*(s : ℝ))*FixedScaleWall.spatialPitch s)/(2*Real.pi) := by
      unfold FixedScaleWall.waveNumber
      ring
    _ = _ := by
      rw [fixed_measured_distance s y e he]
      unfold LayeredWall.carrierNumber
      field_simp [Real.pi_ne_zero]

theorem detector_in_exterior (s : FixedScaleWall.Factor) (y cut : ℤ) (hcut : cut ≤ 170)
    (e : ℕ × Point) (he : e ∈ detectorEvents s y) : depthMask s cut e.2 = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_product.mp he).2
  have hz : e.2.2 = 170*(s : ℤ) := (congrArg Prod.snd hi).symm
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hlow : 0 ≤ 170*(s : ℤ) := by omega
  have hhigh : 170*(s : ℤ) < 390*(s : ℤ) := by omega
  unfold depthMask FixedScaleWall.wrap
  dsimp only
  rw [hz, Int.emod_eq_of_lt hlow hhigh]
  simp [hcut]

def driveRecord (s : FixedScaleWall.Factor) (y : ℤ) (mask : Layer) (f : Source) : ℂ :=
  referenceRecord (detectorEvents s y) (detectorWeight s y) (fun e => response mask f e.1 e.2)

theorem driveRecord_add (s : FixedScaleWall.Factor) (y : ℤ) (mask : Layer) (a b : Source) :
    driveRecord s y mask (a+b) = driveRecord s y mask a+driveRecord s y mask b := by
  simp only [driveRecord, referenceRecord, response_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Exact raw detector equality for any allowed cut. In particular the
measured screen is recovered from the actual depth-71 or depth-75 exit
data, provided all live sources over the respective exterior are retained. -/
theorem raw_screen_of_cut (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ)
    (hup : 60 ≤ cut) (hdown : cut ≤ 170) :
    rawScreen s c y = driveRecord s y (depthMask s cut) (sources (depthMask s cut) s c) := by
  unfold rawScreen coarseRecord driveRecord referenceRecord
  apply Finset.sum_congr rfl
  intro e he
  have h := congrFun (exact_exterior_response s c cut hup e.1) e.2
  rw [restricted, detector_in_exterior s y cut hdown e he, one_mul] at h
  exact congrArg (fun z => detectorWeight s y e*z) h

theorem cuts_agree (s : FixedScaleWall.Factor) (c : Point → ℝ) (y a b : ℤ)
    (ha : 60 ≤ a ∧ a ≤ 170) (hb : 60 ≤ b ∧ b ≤ 170) :
    driveRecord s y (depthMask s a) (sources (depthMask s a) s c) =
      driveRecord s y (depthMask s b) (sources (depthMask s b) s c) :=
  (raw_screen_of_cut s c y a ha.1 ha.2).symm.trans (raw_screen_of_cut s c y b hb.1 hb.2)

structure Contributions where
  interface : ℂ
  matter : ℂ
  restoring : ℂ
  area : ℂ

def Contributions.total (a : Contributions) : ℂ :=
  a.interface+a.matter+a.restoring+a.area

def screenContributions (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ) :
    Contributions :=
  let m := depthMask s cut
  ⟨driveRecord s y m (interfaceSource m s c), driveRecord s y m (matterSource m s c),
    driveRecord s y m (wellSource m s c), driveRecord s y m (areaSource m s c)⟩

/-- The requested same-history raw amplitude. All four terms are summed
coherently by the detector, including any term that survives refinement. -/
theorem raw_screen_from_live_forces (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ)
    (hup : 60 ≤ cut) (hdown : cut ≤ 170) :
    rawScreen s c y = (screenContributions s c y cut).total := by
  rw [raw_screen_of_cut s c y cut hup hdown]
  simp only [sources, driveRecord_add, screenContributions, Contributions.total]

theorem raw_power_from_live_forces (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ)
    (hup : 60 ≤ cut) (hdown : cut ≤ 170) :
    Complex.normSq (rawScreen s c y) = Complex.normSq (screenContributions s c y cut).total :=
  congrArg (fun z => Complex.normSq z) (raw_screen_from_live_forces s c y cut hup hdown)

/-- The exact formula also applies to the periodic axial preparation,
with the original unseeded exterior and no chosen output modes. -/
theorem balanced_raw_screen (s : FixedScaleWall.Factor) :
    ∃ c : Point → ℝ, FixedScaleWall.AxiallyBalanced s c ∧
      (∀ x, c (FixedScaleWall.wrap s x) = c x) ∧
      (∀ x, 7 ≤ c x ∧ c x ≤ 19) ∧
      ∀ y, rawScreen s c y = (screenContributions s c y 71).total := by
  obtain ⟨c, hb, hp, hc⟩ := FixedScaleWall.exists_equilibrium s
  exact ⟨c, hc, hp, hb, fun y => raw_screen_from_live_forces s c y 71 (by norm_num) (by norm_num)⟩

theorem raw_limit_retains_each_contribution (s : ℕ → FixedScaleWall.Factor)
    (c : ℕ → Point → ℝ) (y cut : ℤ) (hup : 60 ≤ cut) (hdown : cut ≤ 170)
    (limits : Contributions)
    (hf : Tendsto (fun n => (screenContributions (s n) (c n) y cut).interface)
      atTop (𝓝 limits.interface))
    (hm : Tendsto (fun n => (screenContributions (s n) (c n) y cut).matter)
      atTop (𝓝 limits.matter))
    (hw : Tendsto (fun n => (screenContributions (s n) (c n) y cut).restoring)
      atTop (𝓝 limits.restoring))
    (ha : Tendsto (fun n => (screenContributions (s n) (c n) y cut).area)
      atTop (𝓝 limits.area)) :
    Tendsto (fun n => Complex.normSq (rawScreen (s n) (c n) y)) atTop (𝓝 (Complex.normSq limits.total)) := by
  have ht : Tendsto (fun n => (screenContributions (s n) (c n) y cut).total)
      atTop (𝓝 limits.total) := ((hf.add hm).add hw).add ha
  simpa only [Function.comp_def, ← raw_screen_from_live_forces _ _ y cut hup hdown] using
    (Complex.continuous_normSq.tendsto limits.total).comp ht

end
end YoungInterference.ExteriorScreen
