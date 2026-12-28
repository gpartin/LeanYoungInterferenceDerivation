/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ScreenSourceLimits

/-! # The signed density balance at the raw live-wall receiver -/
namespace YoungInterference.ScreenDensityLimit

open ExteriorScreen ScreenSourceLimits SlitPlanar SlitSheet Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable section

def densityAcceleration (old now next : Point → Cell ℂ) (x : Point) : ℝ :=
  (chiDensity (next x)-2*chiDensity (now x)+chiDensity (old x))/
    (2*LayeredWall.h^2)+bondLoad (chiDensity ∘ now) x

def incrementBalance (old now next : Point → Cell ℂ) (x : Point) : ℝ :=
  (chiIncrement (next x) (now x)+chiIncrement (old x) (now x))/(2*LayeredWall.h^2) -
    chiBondStrain now x

def radialArea (now : Point → Cell ℂ) (x : Point) : ℝ :=
  (2*(conj (now x).signal*conj (now x).matter-
    conj (now x).clock*conj (now x).matterSide)*bondLoad (area ∘ now) x/361).re

theorem density_balance_solves_for_load (old now : Point → Cell ℂ) (x : Point) :
    let next := LayeredWall.step LayeredWall.h old now
    let r := chiDensity (now x)
    let m := LayeredWellProduct.density (now x).matter (now x).matterSide
    densityAcceleration old now next x-incrementBalance old now next x-radialArea now x =
      -(m+LayeredWellProduct.well r)*r := by
  have h := native_chi_density_step old now x
  dsimp only at h ⊢
  norm_num [densityAcceleration, incrementBalance, radialArea, chiDensity,
    LayeredWall.h] at h ⊢
  linarith only [h]

def projectToSignal (q : Cell ℂ) (r : ℝ) : ℂ :=
  (q.signal / (chiDensity q : ℂ)) * (r : ℂ)

/-- Eliminating the common potential coefficient uses the total χ density
at the same site. At zero density the signal and both potential loads are
already zero, so no positivity assumption on the illuminated exterior is
needed for this identity. -/
theorem local_potential_from_density (old now : Point → Cell ℂ) (x : Point) :
    let next := LayeredWall.step LayeredWall.h old now
    matterLoad now x + wellLoad now x =
      projectToSignal (now x) (densityAcceleration old now next x -
        incrementBalance old now next x-radialArea now x) := by
  dsimp only
  rw [density_balance_solves_for_load]
  by_cases hr : chiDensity (now x) = 0
  · have hv₀ : Complex.normSq (now x).signal = 0 := by
      unfold chiDensity LayeredWellProduct.density at hr
      linarith [Complex.normSq_nonneg (now x).signal, Complex.normSq_nonneg (now x).clock]
    have hv := Complex.normSq_eq_zero.mp hv₀
    simp [matterLoad, wellLoad, projectToSignal, hv]
  · have hr' : (chiDensity (now x) : ℂ) ≠ 0 := by exact_mod_cast hr
    unfold matterLoad wellLoad projectToSignal
    change -(LayeredWellProduct.density (now x).matter (now x).matterSide : ℂ)*(now x).signal +
      -(LayeredWellProduct.well (chiDensity (now x)) : ℂ)*(now x).signal = _
    push_cast
    field_simp
    ring

/-- All differences here are within the original illuminated history. -/
def balanceSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n x => mask x * projectToSignal (liveLayer s c (n+1) x)
    (densityAcceleration (liveLayer s c n) (liveLayer s c (n+1)) (liveLayer s c (n+2)) x -
      incrementBalance (liveLayer s c n) (liveLayer s c (n+1)) (liveLayer s c (n+2)) x -
      radialArea (liveLayer s c (n+1)) x)

theorem balanceSource_eq_potential (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) :
    balanceSource mask s c = matterSource mask s c+wellSource mask s c := by
  funext n x
  change mask x * _ = mask x*matterLoad (liveLayer s c (n+1)) x +
    mask x*wellLoad (liveLayer s c (n+1)) x
  rw [← mul_add]
  congr 1
  exact (local_potential_from_density (liveLayer s c n) (liveLayer s c (n+1)) x).symm

/-- The raw detector tests the signed density balance with the original
dynamics, phase, cut and distance. -/
theorem screen_potential_from_density (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ) :
    (screenContributions s c y cut).matter+(screenContributions s c y cut).restoring =
      driveRecord s y (depthMask s cut) (balanceSource (depthMask s cut) s c) := by
  rw [balanceSource_eq_potential, driveRecord_add]
  rfl

theorem raw_screen_from_density (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ)
    (hup : 60 ≤ cut) (hdown : cut ≤ 170) :
    rawScreen s c y =
      (screenContributions s c y cut).interface +
      driveRecord s y (depthMask s cut) (balanceSource (depthMask s cut) s c) +
      (screenContributions s c y cut).area := by
  rw [← screen_potential_from_density, raw_screen_from_live_forces s c y cut hup hdown]
  unfold Contributions.total
  ring

/-- Only the signed potential pair needs the density balance. If the
matter channel has a limit on its own, the balance identifies the
restoring limit by an exact same-history identity. -/
theorem restoring_limit_from_density (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ)
    (y cut : ℤ) (b m : ℂ)
    (hb : Tendsto (fun n => driveRecord (s n) y (depthMask (s n) cut)
      (balanceSource (depthMask (s n) cut) (s n) (c n))) atTop (𝓝 b))
    (hm : Tendsto (fun n => (screenContributions (s n) (c n) y cut).matter) atTop (𝓝 m)) :
    Tendsto (fun n => (screenContributions (s n) (c n) y cut).restoring) atTop (𝓝 (b-m)) := by
  refine (hb.sub hm).congr' (Eventually.of_forall fun n => ?_)
  rw [← screen_potential_from_density]
  ring

def secondDifference {V : Type*} [AddCommGroup V] [Module ℂ V] (u : ℕ → V) (j : ℕ) : V :=
  u (j+2)-(2:ℂ) • u (j+1)+u j

def temporalFlux {V : Type*} [AddCommGroup V] [Module ℂ V]
    (test : ℕ → V →ₗ[ℂ] ℂ) (u : ℕ → V) (j : ℕ) : ℂ :=
  test j (u (j+1))-test (j+1) (u j)

private theorem temporal_summation_by_parts {V : Type*} [AddCommGroup V] [Module ℂ V]
    (test : ℕ → V →ₗ[ℂ] ℂ) (u : ℕ → V) (N : ℕ) :
    (∑ j ∈ Finset.range N, test (j+1) (secondDifference u j)) =
      (∑ j ∈ Finset.range N, secondDifference test j (u (j+1)))+
        temporalFlux test u N-temporalFlux test u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hstep :
        test (N+1) (secondDifference u N) =
          secondDifference test N (u (N+1))+
            temporalFlux test u (N+1)-temporalFlux test u N := by
      simp only [secondDifference, temporalFlux, map_sub, map_add, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hstep]
    ring

def densityDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Layer :=
  fun x => ((chiDensity (liveLayer s c n x)-361 : ℝ) : ℂ)

def opticalGain (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) (j : ℕ) : Layer :=
  fun x => mask x * ((liveLayer s c j x).signal / (chiDensity (liveLayer s c j x) : ℂ))

def temporalDensitySource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x => opticalGain mask s c (j+1) x * secondDifference (densityDefect s c) j x /
    (2*(LayeredWall.h : ℂ)^2)

def otherBalanceSource (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x => opticalGain mask s c (j+1) x *
    ((bondLoad (chiDensity ∘ liveLayer s c (j+1)) x -
      incrementBalance (liveLayer s c j) (liveLayer s c (j+1)) (liveLayer s c (j+2)) x -
      radialArea (liveLayer s c (j+1)) x : ℝ) : ℂ)

theorem density_balance_source_split (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) :
    balanceSource mask s c = temporalDensitySource mask s c+otherBalanceSource mask s c := by
  funext j x
  simp only [balanceSource, temporalDensitySource, otherBalanceSource, densityAcceleration,
    projectToSignal, opticalGain, secondDifference, densityDefect, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

def densityKick (gain : Layer) : Layer →ₗ[ℂ] Phase where
  toFun f := (0, fun x => gain x*f x/2)
  map_add' f g := by
    apply Prod.ext
    · simp
    · ext x
      simp only [Prod.snd_add, Pi.add_apply]
      ring
  map_smul' a f := by
    apply Prod.ext
    · simp
    · ext x
      change gain x*(a*f x)/2 = a*(gain x*f x/2)
      ring

def densityTest (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (e : ℕ × Point) (j : ℕ) : Layer →ₗ[ℂ] ℂ :=
  if 1 ≤ j ∧ j ≤ e.1 then
    (LinearMap.proj e.2).comp ((LinearMap.snd ℂ Layer Layer).comp
      (((shift mask)^(e.1-j)).comp (densityKick (opticalGain mask s c j))))
  else 0

private theorem density_test_impulse (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (e : ℕ × Point) (j : ℕ) (hj : j < e.1) :
    densityTest mask s c e (j+1) (secondDifference (densityDefect s c) j) =
      (((shift mask)^(e.1-(j+1))) (kick (temporalDensitySource mask s c j))).2 e.2 := by
  have hcond : 1 ≤ j+1 ∧ j+1 ≤ e.1 := ⟨by omega, by omega⟩
  have hk :
      densityKick (opticalGain mask s c (j+1)) (secondDifference (densityDefect s c) j) =
        kick (temporalDensitySource mask s c j) := by
    apply Prod.ext
    · rfl
    · ext x
      simp only [densityKick, LinearMap.coe_mk, AddHom.coe_mk, kick, Pi.smul_apply, smul_eq_mul,
        temporalDensitySource]
      have hh : (LayeredWall.h : ℂ) ≠ 0 := by norm_num [LayeredWall.h]
      field_simp
  unfold densityTest
  split
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply, hk]
  · rename_i hno
    exact (hno hcond).elim

private theorem density_test_initial (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (e : ℕ × Point) (cut : ℤ) (hc : 60 ≤ cut) :
    temporalFlux (densityTest (depthMask s cut) s c e) (densityDefect s c) 0 = 0 := by
  have hgain : opticalGain (depthMask s cut) s c 1 = 0 := by
    funext x
    change depthMask s cut x * ((FixedScaleWall.start s c false x).signal /
      (chiDensity (FixedScaleWall.start s c false x) : ℂ)) = 0
    by_cases hx : cut*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2
    · have hs : 0 ≤ (s : ℤ) := by exact_mod_cast s.pos.le
      have hu := (mul_le_mul_of_nonneg_right hc hs).trans hx
      rw [FixedScaleWall.no_outgoing_seed s c false x hu]
      simp
    · simp [depthMask, hx]
  have hz : (densityKick (0 : Layer)) (densityDefect s c 0) = 0 := by
    apply Prod.ext
    · rfl
    · funext x
      simp [densityKick]
  have hzero : densityTest (depthMask s cut) s c e 0 = 0 := by
    simp [densityTest]
  have hone : densityTest (depthMask s cut) s c e 1 (densityDefect s c 0) = 0 := by
    unfold densityTest
    split
    · simp [hgain, hz]
    · rfl
  simp [temporalFlux, hzero, hone]

def weakTemporalRecord (s : FixedScaleWall.Factor) (c : Point → ℝ) (y cut : ℤ) : ℂ :=
    let mask := depthMask s cut
    ∑ e ∈ detectorEvents s y, detectorWeight s y e *
      ((∑ j ∈ Finset.range e.1, secondDifference (densityTest mask s c e) j
        (densityDefect s c (j+1)))+temporalFlux (densityTest mask s c e) (densityDefect s c) e.1)

/-- Integration by parts against the actual receiver impulse moves both
time differences from density to the live weighted test. The incoming
launch makes the initial exterior flux zero. The terminal flux remains. -/
theorem temporal_density_at_raw_receiver (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (y cut : ℤ) (hc : 60 ≤ cut) :
    driveRecord s y (depthMask s cut) (temporalDensitySource (depthMask s cut) s c) =
      weakTemporalRecord s c y cut := by
  unfold weakTemporalRecord driveRecord FixedScaleScreen.referenceRecord
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have h := temporal_summation_by_parts (densityTest (depthMask s cut) s c e)
    (densityDefect s c) e.1
  rw [density_test_initial s c e cut hc, sub_zero] at h
  rw [← h]
  simp only [response, causalSum, Prod.snd_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact (density_test_impulse (depthMask s cut) s c e j (Finset.mem_range.mp hj)).symm

theorem raw_screen_from_weak_density (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (y cut : ℤ) (hup : 60 ≤ cut) (hdown : cut ≤ 170) :
    rawScreen s c y =
      (screenContributions s c y cut).interface +
      (weakTemporalRecord s c y cut +
        driveRecord s y (depthMask s cut) (otherBalanceSource (depthMask s cut) s c)) +
      (screenContributions s c y cut).area := by
  rw [raw_screen_from_density s c y cut hup hdown, density_balance_source_split,
    driveRecord_add, temporal_density_at_raw_receiver s c y cut hup]

def launchCenter (s : FixedScaleWall.Factor) : Point :=
  (0, 31*(s : ℤ))

theorem seed_at_launch_center (s : FixedScaleWall.Factor) :
    FixedScaleWall.seed s 0 ((FixedScaleWall.wrap s (launchCenter s)).2 : ℝ) = 1/20 := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hsr : 0 < (s : ℝ) := by exact_mod_cast s.pos
  have hz : (FixedScaleWall.wrap s (launchCenter s)).2 = 31*(s : ℤ) := by
    change (31*(s : ℤ)) % (390*(s : ℤ)) = _
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hz]
  push_cast
  simp [FixedScaleWall.seed, show (31:ℝ)*(s:ℝ) < 60*(s:ℝ) by linarith]

/-- The dark axial balance removes the old restoring force and the spring
from the first illuminated axial kick. The incoming wave raises the
squared density by its native amplitude squared at the launch center. -/
theorem first_axial_kick (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hb : FixedScaleWall.AxiallyBalanced s c) :
    let x := launchCenter s
    (liveLayer s c 2 x).clock - (liveLayer s c 1 x).clock =
      -((LayeredWall.h^2*c x*(LayeredWellProduct.well ((c x)^2+1/400) -
        LayeredWellProduct.well ((c x)^2)) : ℝ) : ℂ) := by
  let x := launchCenter s
  change (LayeredWall.step LayeredWall.h (FixedScaleWall.start s c true)
    (FixedScaleWall.start s c false) x).clock - (c x : ℂ) = _
  have hseed : FixedScaleWall.seed s 0 ((FixedScaleWall.wrap s x).2 : ℝ) = 1/20 :=
    seed_at_launch_center s
  have hb' := hb x
  change (FixedScaleWall.matter s x^2 + LayeredWellProduct.well ((c x)^2))*c x +
    2*bondLoad c x = 0 at hb'
  have hbc := congrArg Complex.ofReal hb'
  push_cast at hbc
  simp only [LayeredWall.step, FixedScaleWall.start, Bool.false_eq_true, ite_false, mul_one,
    Complex.normSq_ofReal, add_zero, map_zero, zero_mul, mul_zero, zero_div, hseed]
  have hload : bondLoad (Cell.clock ∘ FixedScaleWall.start s c false) x =
      ((bondLoad c x : ℝ) : ℂ) := by
    change bondLoad (fun y => (c y : ℂ)) x = _
    unfold bondLoad
    push_cast
    rfl
  have hwell : 3*(c x*c x+(1/20)*(1/20)-361)^5/19^8 =
      LayeredWellProduct.well ((c x)^2+1/400) := by
    unfold LayeredWellProduct.well
    ring
  rw [hload, hwell, ← pow_two (FixedScaleWall.matter s x)]
  push_cast
  linear_combination -((LayeredWall.h : ℂ)^2)*hbc

/-- A positive density increment in the flat V3.7 well always changes
the restoring coefficient by at least a positive fifth-power amount. -/
theorem well_positive_gap (r d : ℝ) (hd : 0 ≤ d) :
    3*d^5/(16*19^8) ≤ LayeredWellProduct.well (r+d)-LayeredWellProduct.well r := by
  let a := r-361+d/2
  let b := d/2
  have hdecomp : (r+d-361)^5-(r-361)^5 = 10*a^4*b+20*a^2*b^3+2*b^5 := by
    dsimp [a, b]
    ring
  have hpositive : 0 ≤ 10*a^4*b+20*a^2*b^3 := by
    have : 0 ≤ b := by dsimp [b]; positivity
    positivity
  unfold LayeredWellProduct.well
  rw [← sub_div, ← mul_sub, hdecomp]
  dsimp [b] at hpositive ⊢
  nlinarith only [hpositive]

def launchGap : ℝ := LayeredWall.h^2*7*(3*(1/400)^5/(16*19^8))

theorem launchGap_pos : 0 < launchGap := by
  norm_num [launchGap, LayeredWall.h]

theorem first_axial_kick_lower (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hb : FixedScaleWall.AxiallyBalanced s c) (hlo : 7 ≤ c (launchCenter s)) :
    launchGap ≤ ‖(liveLayer s c 2 (launchCenter s)).clock -
      (liveLayer s c 1 (launchCenter s)).clock‖ := by
  rw [first_axial_kick s c hb, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h := well_positive_gap ((c (launchCenter s))^2) (1/400) (by norm_num)
  have hp : 0 ≤ LayeredWellProduct.well ((c (launchCenter s))^2+1/400) -
      LayeredWellProduct.well ((c (launchCenter s))^2) := (by norm_num : (0:ℝ) ≤ _).trans h
  rw [abs_of_nonneg (by positivity)]
  unfold launchGap
  gcongr

/-- The launch and next axial reading are separated even as the two
measured times coalesce. A continuous reference at launch cannot be the
common pointwise limit of these two samples. -/
theorem no_common_continuous_launch_value (s : ℕ → FixedScaleWall.Factor)
    (c : ℕ → Point → ℝ) (hb : ∀ n, FixedScaleWall.AxiallyBalanced (s n) (c n))
    (hlo : ∀ n, 7 ≤ c n (launchCenter (s n))) (z : ℂ)
    (h₁ : Tendsto (fun n => (liveLayer (s n) (c n) 1 (launchCenter (s n))).clock) atTop (𝓝 z))
    (h₂ : Tendsto (fun n => (liveLayer (s n) (c n) 2 (launchCenter (s n))).clock) atTop (𝓝 z)) :
    False := by
  have h := (h₂.sub h₁).norm
  rw [sub_self, norm_zero] at h
  have hle := ge_of_tendsto h (Eventually.of_forall fun n =>
    first_axial_kick_lower (s n) (c n) (hb n) (hlo n))
  exact (not_le_of_gt launchGap_pos) hle

theorem no_continuous_launch_reference (c : ℕ → Point → ℝ)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hlo : ∀ n, 7 ≤ c n (launchCenter n.succPNat))
    (ref : ℝ → ℂ) (hc : ContinuousAt ref 0)
    (h₁ : Tendsto (fun n => (liveLayer n.succPNat (c n) 1 (launchCenter n.succPNat)).clock -
      ref 0) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (liveLayer n.succPNat (c n) 2 (launchCenter n.succPNat)).clock -
      ref (LayeredWall.h*FixedScaleWall.spatialPitch n.succPNat)) atTop (𝓝 0)) :
    False := by
  have ht : Tendsto (fun n : ℕ => LayeredWall.h * FixedScaleWall.spatialPitch n.succPNat)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using FixedScaleWall.pitch_tendsTo_zero.const_mul LayeredWall.h
  have h₁' := h₁.add (tendsto_const_nhds (x := ref 0) (f := atTop))
  have h₂' := h₂.add (hc.tendsto.comp ht)
  exact no_common_continuous_launch_value (fun n : ℕ => n.succPNat) c hb hlo (ref 0)
    (by simpa only [sub_add_cancel, zero_add] using h₁')
    (by simpa only [Function.comp_apply, sub_add_cancel, zero_add] using h₂')

end
end YoungInterference.ScreenDensityLimit
