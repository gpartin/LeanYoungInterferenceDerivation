/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.DarkScreenLimit
import LeanYoungInterferenceDerivation.ScreenDensityLimit
import LeanYoungInterferenceDerivation.LayeredFlightBudget

/-! # Local chi compensation and its signed contribution to the raw screen -/
namespace YoungInterference.LiveChiCompensation

open ExteriorScreen ScreenDensityLimit SlitPlanar SlitSheet
open LayeredWellProduct

noncomputable section

theorem well_strict_mono : StrictMono well := by
  intro r t h
  have hd : 0 < t-r := sub_pos.mpr h
  have hg := well_positive_gap r (t-r) hd.le
  rw [show r+(t-r) = t by ring] at hg
  have hpositive : 0 < 3*(t-r)^5/(16*19^8) := by positivity
  exact sub_pos.mp (hpositive.trans_le hg)

def transverseLoad (a : ℝ) (v : ℂ) : ℂ :=
  -(↑(well (a^2+Complex.normSq v)-well (a^2)) : ℂ)*v

def axialLoad (a : ℝ) (u v : ℂ) : ℂ :=
  -(↑(well (density u v)-well (a^2+Complex.normSq v)) : ℂ)*v

theorem illuminated_load_split (a : ℝ) (u v : ℂ) :
    transverseLoad a v+axialLoad a u v = -(↑(well (density u v)-well (a^2)) : ℂ)*v := by
  simp only [transverseLoad, axialLoad, Complex.ofReal_sub]
  ring

/-- Cancelling the transverse contribution locally requires that the live
total density restore the dark density at that site. -/
theorem compensation_iff_density_restored (a : ℝ) (u v : ℂ) (hv : v ≠ 0) :
    transverseLoad a v+axialLoad a u v = 0 ↔ density u v = a^2 := by
  rw [illuminated_load_split, mul_eq_zero]
  simp only [hv, or_false, neg_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero]
  exact well_strict_mono.injective.eq_iff

theorem well_absolute_gap (r t : ℝ) :
    3*|r-t|^5/(16*19^8) ≤ |well r-well t| := by
  have hforward (a b : ℝ) (h : b ≤ a) :
      3*|a-b|^5/(16*19^8) ≤ |well a-well b| := by
    have hg := well_positive_gap b (a-b) (sub_nonneg.mpr h)
    rw [show b+(a-b) = a by ring] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hg.trans (le_abs_self _)
  rcases le_total t r with h|h
  · exact hforward r t h
  · rw [abs_sub_comm r t, abs_sub_comm (well r) (well t)]
    exact hforward t r h

theorem uncompensated_density_controls_local_force (a : ℝ) (u v : ℂ) :
    (3*|density u v-a^2|^5/(16*19^8))*‖v‖ ≤ ‖transverseLoad a v+axialLoad a u v‖ := by
  rw [illuminated_load_split, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (well_absolute_gap _ _) (norm_nonneg v)

theorem density_excess_leaves_transverse_floor (a : ℝ) (u v : ℂ) :
    Complex.normSq v-a^2 ≤ density u v-a^2 := by
  unfold density
  linarith only [Complex.normSq_nonneg u]

/-- Above the dark axial density, the transverse wave is too large for
axial depletion alone to compensate it. This bounds the illuminated
restoring increment even if the live axial component falls to zero. -/
theorem local_force_floor_above_axial_capacity (a : ℝ) (u v : ℂ)
    (h : a^2 ≤ Complex.normSq v) :
    (3*(Complex.normSq v-a^2)^5/(16*19^8))*‖v‖ ≤ ‖transverseLoad a v+axialLoad a u v‖ := by
  have hd := density_excess_leaves_transverse_floor a u v
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr h)
    (hd.trans (le_abs_self (density u v-a^2))) 5
  refine le_trans ?_ (uncompensated_density_controls_local_force a u v)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (by norm_num)) (norm_nonneg v)

def transverseSource (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x => depthMask s 71 x*transverseLoad (c x) (signal s c (j+1) x)

def axialSource (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x => depthMask s 71 x*axialLoad (c x)
    (liveLayer s c (j+1) x).clock (signal s c (j+1) x)

/-- All three sources are evaluated on the exact same live history. -/
theorem restoring_source_from_compensation (s : FixedScaleWall.Factor) (c : Point → ℝ) :
    wellSource (depthMask s 71) s c = DarkScreenLimit.darkWellSource s c+
      (transverseSource s c+axialSource s c) := by
  rw [DarkScreenLimit.native_well_source_split]
  congr 1
  funext j x
  simp only [transverseSource, axialSource, Pi.add_apply, ← mul_add, illuminated_load_split,
    DarkScreenLimit.illuminatedWellSource, signal, Function.comp_apply, mul_assoc]

theorem restoring_screen_from_compensation (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    (screenContributions s c y 71).restoring =
      driveRecord s y (depthMask s 71) (DarkScreenLimit.darkWellSource s c)+
        (driveRecord s y (depthMask s 71) (transverseSource s c)+
          driveRecord s y (depthMask s 71) (axialSource s c)) := by
  change driveRecord s y (depthMask s 71) (wellSource (depthMask s 71) s c) = _
  rw [restoring_source_from_compensation, driveRecord_add, driveRecord_add]

theorem raw_screen_from_compensation (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    let q := screenContributions s c y 71
    rawScreen s c y = q.interface+q.matter+
      (driveRecord s y (depthMask s 71) (DarkScreenLimit.darkWellSource s c)+
        (driveRecord s y (depthMask s 71) (transverseSource s c)+
          driveRecord s y (depthMask s 71) (axialSource s c)))+q.area := by
  dsimp only
  rw [raw_screen_from_live_forces s c y 71 (by norm_num) (by norm_num),
    Contributions.total, restoring_screen_from_compensation]

theorem illuminated_source_zero_of_compensation (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (h : ∀ j x, depthMask s 71 x = 1 → signal s c (j+1) x ≠ 0 →
      density (liveLayer s c (j+1) x).clock (signal s c (j+1) x) = (c x)^2) :
    DarkScreenLimit.illuminatedWellSource s c = 0 := by
  funext j x
  by_cases hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2
  · have hm : depthMask s 71 x = 1 := ite_eq_left hx
    by_cases hv : signal s c (j+1) x = 0
    · simp only [DarkScreenLimit.illuminatedWellSource, hv, mul_zero, Pi.zero_apply]
    · have hcomp := h j x hm hv
      change density (liveLayer s c (j+1) x).clock (liveLayer s c (j+1) x).signal =
        (c x)^2 at hcomp
      simp [DarkScreenLimit.illuminatedWellSource, hcomp]
  · simp [DarkScreenLimit.illuminatedWellSource, depthMask, hx]

theorem restoring_screen_eq_dark_of_compensation (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (h : ∀ j x, depthMask s 71 x = 1 → signal s c (j+1) x ≠ 0 →
      density (liveLayer s c (j+1) x).clock (signal s c (j+1) x) = (c x)^2) :
    (screenContributions s c y 71).restoring =
      driveRecord s y (depthMask s 71) (DarkScreenLimit.darkWellSource s c) := by
  change driveRecord s y (depthMask s 71) (wellSource (depthMask s 71) s c) = _
  rw [DarkScreenLimit.native_well_source_split, illuminated_source_zero_of_compensation s c h,
    add_zero]

private theorem matter_at_launch_zero (s : FixedScaleWall.Factor) :
    FixedScaleWall.matter s (launchCenter s) = 0 := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hwrap : (FixedScaleWall.wrap s (launchCenter s)).2 = 31*(s : ℤ) := by
    change (31*(s : ℤ)) % (390*(s : ℤ)) = _
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnot (a : ℤ) (ha : 60 ≤ a) : ¬ FixedScaleWall.filledLayer s (31*(s : ℤ)) a := by
    intro hf
    have h := mul_le_mul_of_nonneg_right ha hs.le
    have hlo := hf.1
    omega
  unfold FixedScaleWall.matter
  simp only [hwrap, hnot 60 (by decide), hnot 65 (by decide), hnot 70 (by decide),
    or_self, false_and, ite_false]

private theorem seed_norm_le (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (previous : Bool) (x : Point) : ‖(FixedScaleWall.start s c previous x).signal‖ ≤ 1/20 := by
  change ‖(FixedScaleWall.seed s (if previous then -LayeredWall.h else 0)
    ((FixedScaleWall.wrap s x).2 : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact FixedScaleWall.seed_amplitude_bound s _ _

private theorem initial_well_bounds (b : ℝ) (hb₀ : 7 ≤ b) (hb₁ : b ≤ 19) :
    |b^2-361| ≤ 312 ∧ |b^2+1/400-361| ≤ 312 := by
  have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hb₀ 2
  have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ b) hb₁ 2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private theorem first_axial_density_drop (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hb : FixedScaleWall.AxiallyBalanced s c)
    (hlo : 7 ≤ c (launchCenter s)) (hhi : c (launchCenter s) ≤ 19) :
    (c (launchCenter s))^2-Complex.normSq (liveLayer s c 2 (launchCenter s)).clock ≤ 1/1000 := by
  let b := c (launchCenter s)
  let g := well (b^2+1/400)-well (b^2)
  let d := LayeredWall.h^2*b*g
  have ⟨h₀,h₁⟩ := initial_well_bounds b hlo hhi
  have hg₀ : 0 ≤ g := sub_nonneg.mpr (well_strict_mono.monotone (by linarith))
  have hg₁ : g ≤ 9/400 := by
    have hg : |g| ≤ 9*|b^2+1/400-b^2| :=
      LayeredFlightBudget.well_diff (b^2+1/400) (b^2) h₁ h₀
    rw [show |b^2+1/400-b^2| = (1:ℝ)/400 by rw [show b^2+1/400-b^2 = (1:ℝ)/400 by ring]; norm_num,
      abs_of_nonneg hg₀] at hg
    linarith
  have hd₁ : d ≤ (1/16384)*19*(9/400) := by
    unfold d
    rw [show LayeredWall.h^2 = (1:ℝ)/16384 by norm_num [LayeredWall.h], mul_assoc]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul (show b ≤ 19 from hhi) hg₁ hg₀ (by norm_num : (0:ℝ) ≤ 19))
      (by norm_num : (0:ℝ) ≤ 1/16384)
  have hclock : (liveLayer s c 2 (launchCenter s)).clock = (↑(b-d) : ℂ) := by
    have he := first_axial_kick s c hb
    change (liveLayer s c 2 (launchCenter s)).clock-(b : ℂ) = -(d : ℂ) at he
    rw [Complex.ofReal_sub]
    linear_combination he
  rw [hclock, Complex.normSq_ofReal, ← pow_two]
  change b^2-(b-d)^2 ≤ _
  calc
    _ ≤ (2*b)*d := by nlinarith only [sq_nonneg d]
    _ ≤ 38*((1/16384)*19*(9/400)) := by
      have h := mul_le_mul_of_nonneg_left hd₁ (by linarith : 0 ≤ 2*b)
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith : 2*b ≤ 38) (by norm_num))
    _ ≤ _ := by norm_num

private theorem first_transverse_stays_nonzero (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hlo : 7 ≤ c (launchCenter s)) (hhi : c (launchCenter s) ≤ 19) :
    (9:ℝ)/200 ≤ ‖signal s c 2 (launchCenter s)‖ := by
  let x := launchCenter s
  let b := c x
  have hv : signal s c 1 x = (1:ℂ)/20 := by
    change (FixedScaleWall.seed s 0 ((FixedScaleWall.wrap s x).2 : ℝ) : ℂ) = _
    rw [seed_at_launch_center s]
    norm_num
  have ha : ‖signal s c 0 x‖ ≤ 1/20 := seed_norm_le s c true x
  have hn (z : Point) : ‖signal s c 1 z-0‖ ≤ 1/20 := by
    rw [sub_zero]
    exact seed_norm_le s c false z
  have hL := LayeredFlightBudget.bond_error (f := signal s c 1) (g := 0) (by norm_num) hn x
  have hz : bondLoad (0 : Layer) x = 0 := by simp [bondLoad]
  rw [hz, sub_zero] at hL
  have hm : (liveLayer s c 1 x).matter = 0 := by
    change (FixedScaleWall.matter s x : ℂ)*1 = 0
    rw [matter_at_launch_zero s]
    norm_num
  have hside : (liveLayer s c 1 x).matterSide = 0 := rfl
  have hc : (liveLayer s c 1 x).clock = (b : ℂ) := rfl
  have hD : density (liveLayer s c 1 x).clock (liveLayer s c 1 x).signal = b^2+1/400 := by
    change density (liveLayer s c 1 x).clock (signal s c 1 x) = _
    rw [hc, hv]
    norm_num [density, Complex.normSq_div, Complex.normSq_ofReal]
    ring
  have hwell : wellLoad (liveLayer s c 1) x = -(↑(well (b^2+1/400)) : ℂ)*(1/20) := by
    unfold wellLoad
    rw [hD]
    congr 1
  have hmag : ‖wellLoad (liveLayer s c 1) x‖ ≤ 550/20 := by
    rw [hwell, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      norm_div, norm_one, Complex.norm_ofNat]
    convert mul_le_mul_of_nonneg_right
      (LayeredFlightBudget.well_bound _ (initial_well_bounds b hlo hhi).2)
      (show (0:ℝ) ≤ 1/20 by norm_num) using 1; ring
  have hstep' := native_signal_step s c 0 x
  have hforce : matterLoad (liveLayer s c 1) x = 0 ∧ areaLoad (liveLayer s c 1) x = 0 := by
    simp [matterLoad, areaLoad, hm, hside, density]
  simp only [Nat.zero_add, hforce.1, hforce.2, add_zero, hv] at hstep'
  have heng : ‖(LayeredWall.h : ℂ)^2*(-2*bondLoad (signal s c 1) x+wellLoad (liveLayer s c 1) x)‖
      ≤ (1:ℝ)/500 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hk := norm_add_le (-2*bondLoad (signal s c 1) x) (wellLoad (liveLayer s c 1) x)
    rw [norm_mul, norm_neg, Complex.norm_ofNat] at hk
    have hw : ‖-2*bondLoad (signal s c 1) x+wellLoad (liveLayer s c 1) x‖ ≤ 63/2 := by
      linarith only [hk, hL, hmag]
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans (by norm_num [LayeredWall.h])
  have he := norm_add_le
    (signal s c 2 x)
    (signal s c 0 x-(LayeredWall.h : ℂ)^2*(-2*bondLoad (signal s c 1) x+
      wellLoad (liveLayer s c 1) x))
  have he' := norm_sub_le
    (signal s c 0 x)
    ((LayeredWall.h : ℂ)^2*(-2*bondLoad (signal s c 1) x+wellLoad (liveLayer s c 1) x))
  have hs : signal s c 2 x+(signal s c 0 x-(LayeredWall.h : ℂ)^2*(-2*bondLoad (signal s c 1) x+
      wellLoad (liveLayer s c 1) x)) = (1:ℂ)/10 := by
    rw [hstep']
    ring
  rw [hs, norm_div, norm_one, Complex.norm_ofNat] at he
  change (9:ℝ)/200 ≤ ‖signal s c 2 x‖
  linarith only [he, he', ha, heng]

/-- The exact first update lowers axial density but leaves a positive
total excess at the launch center, uniformly over the refinements. -/
theorem first_update_retains_density_excess (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hb : FixedScaleWall.AxiallyBalanced s c)
    (hlo : 7 ≤ c (launchCenter s)) (hhi : c (launchCenter s) ≤ 19) :
    (1:ℝ)/1000 ≤ density (liveLayer s c 2 (launchCenter s)).clock
      (liveLayer s c 2 (launchCenter s)).signal-(c (launchCenter s))^2 := by
  have ha := first_axial_density_drop s c hb hlo hhi
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/200)
    (first_transverse_stays_nonzero s c hlo hhi) 2
  rw [← Complex.normSq_eq_norm_sq] at hv
  change (9/200:ℝ)^2 ≤ Complex.normSq (liveLayer s c 2 (launchCenter s)).signal at hv
  norm_num at hv
  unfold density
  linarith only [ha, hv]

end
end YoungInterference.LiveChiCompensation
