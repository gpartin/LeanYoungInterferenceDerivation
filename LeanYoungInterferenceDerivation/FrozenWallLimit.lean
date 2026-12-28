/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.FrozenWallReference
import LeanYoungInterferenceDerivation.DarkScreenLimit
import LeanYoungInterferenceDerivation.ScreenDensityLimit

/-! # The nonlinear well in a fixed-scale frozen wall limit -/
namespace YoungInterference.FrozenWallLimit

open ExteriorScreen ExteriorStability FrozenWallReference SlitSheet FixedScaleScreen Filter
open scoped Topology

noncomputable section

def hardening : ℝ := 3/(16*19^8)

theorem hardening_pos : 0 < hardening := by norm_num [hardening]

theorem frozen_well_dominates (a : ℝ) (v : ℂ) :
    hardening*‖v‖^11 ≤
      ‖(LayeredWellProduct.well (a^2+‖v‖^2) : ℂ)*v‖+
        |LayeredWellProduct.well (a^2)| * ‖v‖ := by
  have hg := ScreenDensityLimit.well_positive_gap (a^2) (‖v‖^2) (sq_nonneg _)
  have hg' : hardening*‖v‖^10 ≤
      LayeredWellProduct.well (a^2+‖v‖^2)-LayeredWellProduct.well (a^2) := by
    convert hg using 1
    unfold hardening
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← add_mul]
  have ha : LayeredWellProduct.well (a^2+‖v‖^2)-LayeredWellProduct.well (a^2) ≤
      |LayeredWellProduct.well (a^2+‖v‖^2)|+|LayeredWellProduct.well (a^2)| := by
    linarith only [le_abs_self (LayeredWellProduct.well (a^2+‖v‖^2)),
      neg_le_abs (LayeredWellProduct.well (a^2))]
  calc
    _ = (hardening*‖v‖^10)*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hg'.trans ha) (norm_nonneg v)

def frozenAcceleration (s : FixedScaleWall.Factor) (c : Point → ℝ) (j : ℕ) (x : Point) : ℂ :=
  (frozenSignal s c (j+2) x-2*frozenSignal s c (j+1) x+frozenSignal s c j x)/
    (LayeredWall.h : ℂ)^2

def frozenCurvature (s : FixedScaleWall.Factor) (c : Point → ℝ) (e : ℕ × Point) : ℝ :=
  ‖frozenAcceleration s c e.1 e.2‖+2*‖bondLoad (frozenSignal s c (e.1+1)) e.2‖

theorem frozen_well_force_exterior (s : FixedScaleWall.Factor) (c : Point → ℝ) (j : ℕ) (x : Point)
    (hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2) :
    (LayeredWellProduct.well ((c x)^2+‖frozenSignal s c (j+1) x‖^2) : ℂ)*
        frozenSignal s c (j+1) x =
      -(frozenAcceleration s c j x+2*bondLoad (frozenSignal s c (j+1)) x) := by
  have hm := matter_zero_at_cut s x hx
  have hs := frozen_signal_step s c j x
  simp only [matterLoad, wellLoad, areaLoad, frozenLayer, heldLayer, hm, Complex.ofReal_zero,
    map_zero, add_zero, LayeredWellProduct.density, Complex.normSq_eq_norm_sq] at hs
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  unfold frozenAcceleration
  rw [hs]
  have hh : (LayeredWall.h : ℂ) ≠ 0 := by norm_num [LayeredWall.h]
  field_simp
  ring

/-- The illuminated frozen well is still active on the material-free
screen. Small temporal and spatial curvature can only support a small
transverse field in the limit where the dark well vanishes. -/
theorem frozen_sample_bound (s : FixedScaleWall.Factor) (c : Point → ℝ) (e : ℕ × Point)
    (hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s e.2).2) :
    hardening*‖frozenSignal s c (e.1+1) e.2‖^11 ≤
      frozenCurvature s c e+
        |LayeredWellProduct.well ((c e.2)^2)| * ‖frozenSignal s c (e.1+1) e.2‖ := by
  refine (frozen_well_dominates (c e.2) _).trans (add_le_add ?_ le_rfl)
  rw [frozen_well_force_exterior s c e.1 e.2 hx, norm_neg]
  unfold frozenCurvature
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_ofNat])

def ScreenPoint (s : FixedScaleWall.Factor) (y : ℤ) (e : ℕ × Point) : Prop :=
  e.1 ≤ 7015*(s : ℕ) ∧ e.2.2 = 170*(s : ℤ) ∧
    ∃ i : ℤ, -((s : ℤ)/2) ≤ i ∧ i ≤ (s : ℤ)/2 ∧ e.2.1 = y*(s : ℤ)+i

private theorem screen_point_of_event (s : FixedScaleWall.Factor) (y : ℤ) (e : ℕ × Point)
    (he : e ∈ detectorEvents s y) : ScreenPoint s y e := by
  have h := Finset.mem_product.mp he
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h.2
  have hi' := Finset.mem_Icc.mp hi
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1), (congrArg Prod.snd heq).symm,
    i, hi'.1, hi'.2, (congrArg Prod.fst heq).symm⟩

private theorem cut_of_screen_point (s : FixedScaleWall.Factor) (y : ℤ) (e : ℕ × Point)
    (he : ScreenPoint s y e) : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s e.2).2 := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  change 71*(s : ℤ) ≤ e.2.2 % (390*(s : ℤ))
  rw [he.2.1, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem dark_well_small_at_detector (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ e, ScreenPoint n.succPNat y e →
        |LayeredWellProduct.well ((c n e.2)^2)| < ε := by
  obtain ⟨δ,hδ,hlim,hwell⟩ := DarkScreenLimit.dark_uniform_envelope c hlo hhi hb hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn e he
  have hm : tileMask n.succPNat 71 (tilePoint n.succPNat e.2) = 1 := by
    have hmask : depthMask n.succPNat 71 e.2 = 1 := by
      unfold depthMask
      rw [ite_eq_left (cut_of_screen_point n.succPNat y e he)]
    have h := (tile_mask_lifts n.succPNat 71 e.2).trans hmask
    simpa only [Complex.ofReal_re, Complex.one_re] using (congrArg Complex.re h)
  have hw := hwell n (tilePoint n.succPNat e.2)
  simp only [DarkScreenLimit.darkTileWell, hm, one_mul, tile_representative_wrap, hp] at hw
  have hs : (1:ℝ) ≤ n.succPNat := by exact_mod_cast n.succPNat.pos
  have hs₂ : (1:ℝ) ≤ (n.succPNat : ℝ)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hs 2
  exact hw.trans_lt ((div_le_self (hδ n) hs₂).trans_lt (hN n hn))

theorem frozen_samples_small_of_curvature (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ)
    (hcurv : ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ e, ScreenPoint n.succPNat y e →
      frozenCurvature n.succPNat (c n) e < η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ e, ScreenPoint n.succPNat y e →
        ‖frozenSignal n.succPNat (c n) (e.1+1) e.2‖ < ε := by
  let m := hardening*ε^10/2
  have hm : 0 < m := div_pos (mul_pos hardening_pos (pow_pos hε _)) (by norm_num)
  obtain ⟨NC,hC⟩ := eventually_atTop.mp (hcurv (m*ε) (mul_pos hm hε))
  obtain ⟨ND,hD⟩ := eventually_atTop.mp (dark_well_small_at_detector c hlo hhi hb hp y m hm)
  refine eventually_atTop.mpr ⟨max NC ND, ?_⟩
  intro n hn e he
  let a := ‖frozenSignal n.succPNat (c n) (e.1+1) e.2‖
  change a < ε
  by_contra! ha
  have hC' : frozenCurvature n.succPNat (c n) e < m*ε :=
    hC n ((le_max_left _ _).trans hn) e he
  have hCa : frozenCurvature n.succPNat (c n) e < m*a :=
    hC'.trans_le (mul_le_mul_of_nonneg_left ha hm.le)
  have hD' : |LayeredWellProduct.well ((c n e.2)^2)| < m :=
    hD n ((le_max_right _ _).trans hn) e he
  have hDa := mul_lt_mul_of_pos_right hD' (hε.trans_le ha)
  have h11 : (hardening*ε^10)*a ≤ hardening*a^11 := by
    rw [show hardening*a^11 = (hardening*a^10)*a by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ha 10) hardening_pos.le)
      (hε.trans_le ha).le
  have hbound := frozen_sample_bound n.succPNat (c n) e
    (cut_of_screen_point n.succPNat y e he)
  change hardening*a^11 ≤ frozenCurvature n.succPNat (c n) e+
    |LayeredWellProduct.well ((c n e.2)^2)| * a at hbound
  have heq : (hardening*ε^10)*a = 2*(m*a) := by unfold m; ring
  rw [heq] at h11
  linarith only [h11, hbound, hCa, hDa]

private theorem frozen_screen_bound (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (η : ℝ) (hη : 0 ≤ η) (h : ∀ e, ScreenPoint s y e → ‖frozenSignal s c (e.1+1) e.2‖ ≤ η) :
    ‖frozenScreen s c y‖ ≤ (14032*LayeredWall.h)*η := by
  unfold frozenScreen referenceRecord
  calc
    _ ≤ (∑ e ∈ detectorEvents s y, ‖detectorWeight s y e‖)*η := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e he
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h e (screen_point_of_event s y e he)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (detector_weight_mass_le s y) hη

/-- A regular frozen continuum wave would have vanishing native time
and space second differences on the detector. In that regime the raw
carrier tends to zero. A nonzero fringe therefore requires a different
limit argument, retaining the effect of the illuminated well. -/
theorem regular_frozen_screen_tends_to_zero (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ)
    (hcurv : ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ e, ScreenPoint n.succPNat y e →
      frozenCurvature n.succPNat (c n) e < η) :
    Tendsto (fun n : ℕ => frozenScreen n.succPNat (c n) y) atTop (𝓝 0) := by
  let W := 14032*LayeredWall.h
  have hW : 0 < W := by norm_num [W, LayeredWall.h]
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (frozen_samples_small_of_curvature c hlo hhi hb hp y hcurv
    (ε/(2*W)) (by positivity))
  refine ⟨N, ?_⟩
  intro n hn
  rw [dist_zero_right]
  have hsmall : ∀ e, ScreenPoint n.succPNat y e →
      ‖frozenSignal n.succPNat (c n) (e.1+1) e.2‖ ≤ ε/(2*W) := by
    intro e he
    exact (hN n hn e he).le
  calc
    _ ≤ W*(ε/(2*W)) := frozen_screen_bound n.succPNat (c n) y _ (by positivity) hsmall
    _ = ε/2 := by field_simp
    _ < ε := by linarith

end
end YoungInterference.FrozenWallLimit
