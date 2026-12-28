/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LiveChiCompensation
import LeanYoungInterferenceDerivation.ReceiverTimeBound

/-! # Signed margin and time-primitive budget for the illuminated restoring force -/
namespace YoungInterference.IlluminatedFringeBudget

open ExteriorScreen ExteriorStability RefinementDefect ReceiverTimeBound
open DarkScreenLimit LayeredMargins SlitSheet Filter
open scoped Topology

noncomputable section

def untouchedTone (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℂ :=
  let q := screenContributions s c y 71
  q.interface+q.matter+driveRecord s y (depthMask s 71) (darkWellSource s c)+q.area

def illuminationTone (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℂ :=
  driveRecord s y (depthMask s 71) (illuminatedWellSource s c)

/-- Both terms on the right are components of one exact live history.
The first term is the collection of the other drives on that history. -/
theorem raw_screen_illumination_split (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    rawScreen s c y = untouchedTone s c y+illuminationTone s c y := by
  rw [raw_screen_from_live_forces s c y 71 (by norm_num) (by norm_num)]
  unfold untouchedTone illuminationTone Contributions.total screenContributions
  dsimp only
  rw [native_well_source_split, driveRecord_add]
  abel

def illuminationStep (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) (j : ℕ) : ℂ :=
  ∑ x ∈ detectorSites s y, receiverDifference s y j x*
    response (depthMask s 71) (primitive (illuminatedWellSource s c)) (j+1) x

theorem illumination_tone_as_signed_sum (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    illuminationTone s c y = ∑ j ∈ Finset.range (7015*(s : ℕ)+1), illuminationStep s c y j :=
  drive_as_tested_primitive s y (depthMask s 71) (illuminatedWellSource s c)

def signedIllumination (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1),
    linearMargin k (untouchedTone s c b) (untouchedTone s c d)
      (illuminationStep s c b j) (illuminationStep s c d j)

private theorem linear_margin_sum (k : ℝ) (a b : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    linearMargin k a b (∑ j ∈ Finset.range n, f j) (∑ j ∈ Finset.range n, g j) =
      ∑ j ∈ Finset.range n, linearMargin k a b (f j) (g j) := by
  induction n with
  | zero => simp [linearMargin]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [linearMargin, mul_add, Complex.add_re]
    ring

theorem signed_illumination_is_exact (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ) :
    linearMargin k (untouchedTone s c b) (untouchedTone s c d)
      (illuminationTone s c b) (illuminationTone s c d) = signedIllumination s c b d k := by
  rw [illumination_tone_as_signed_sum s c b, illumination_tone_as_signed_sum s c d]
  exact linear_margin_sum _ _ _ _ _ _

/-- The adverse change in the true raw margin has one jointly signed
linear term and a dark quadratic cost. The bright quadratic term is
retained in the exact identity. -/
theorem raw_margin_illumination_identity (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ)
    (k : ℝ) :
    margin k (rawScreen s c b) (rawScreen s c d) =
      margin k (untouchedTone s c b) (untouchedTone s c d)+signedIllumination s c b d k+
        k*Complex.normSq (illuminationTone s c b)-Complex.normSq (illuminationTone s c d) := by
  rw [raw_screen_illumination_split s c b, raw_screen_illumination_split s c d, margin_error_exact,
    signed_illumination_is_exact]

def realIllumination (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), (illuminationStep s c y j).re

def imaginaryIllumination (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), (illuminationStep s c y j).im

theorem dark_cost_as_signed_quadratures (s : FixedScaleWall.Factor) (c : Point → ℝ) (d : ℤ) :
    Complex.normSq (illuminationTone s c d) =
      (realIllumination s c d)^2+(imaginaryIllumination s c d)^2 := by
  rw [illumination_tone_as_signed_sum, Complex.normSq_apply]
  simp only [realIllumination, imaginaryIllumination, Complex.re_sum, Complex.im_sum, pow_two]

/-- Cancellation can be used separately in both signed dark quadratures.
No absolute-value accumulation over source times or positions is needed
when those two directional tests are controlled. -/
theorem raw_margin_from_signed_tests (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ)
    (k L R I : ℝ) (hk : 0 ≤ k)
    (hL : -L ≤ signedIllumination s c b d k)
    (hR : |realIllumination s c d| ≤ R) (hI : |imaginaryIllumination s c d| ≤ I)
    (hreserve : L+R^2+I^2 < margin k (untouchedTone s c b) (untouchedTone s c d)) :
    0 < margin k (rawScreen s c b) (rawScreen s c d) := by
  have hr := pow_le_pow_left₀ (abs_nonneg _) hR 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) hI 2
  rw [sq_abs] at hr hi
  rw [raw_margin_illumination_identity, dark_cost_as_signed_quadratures s c d]
  linarith only [hL, hr, hi, hreserve, mul_nonneg hk (Complex.normSq_nonneg (illuminationTone s c b))]

def adverseTestCost (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), max
    (-(linearMargin k (untouchedTone s c b) (untouchedTone s c d)
      (illuminationStep s c b j) (illuminationStep s c d j))) 0

def realTestCost (s : FixedScaleWall.Factor) (c : Point → ℝ) (d : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), |(illuminationStep s c d j).re|

def imaginaryTestCost (s : FixedScaleWall.Factor) (c : Point → ℝ) (d : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), |(illuminationStep s c d j).im|

theorem raw_margin_from_adverse_time_budget (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (b d : ℤ) (k : ℝ) (hk : 0 ≤ k)
    (h : adverseTestCost s c b d k+(realTestCost s c d)^2+(imaginaryTestCost s c d)^2 <
      margin k (untouchedTone s c b) (untouchedTone s c d)) :
    0 < margin k (rawScreen s c b) (rawScreen s c d) := by
  apply raw_margin_from_signed_tests s c b d k _ _ _ hk _ _ _ h
  · unfold adverseTestCost signedIllumination
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    linarith only [le_max_left (-(linearMargin k (untouchedTone s c b) (untouchedTone s c d)
      (illuminationStep s c b j) (illuminationStep s c d j))) (0:ℝ)]
  · exact Finset.abs_sum_le_sum_abs _ _
  · exact Finset.abs_sum_le_sum_abs _ _

def timeBudgetPasses (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ) : Prop :=
  adverseTestCost s c b d k+(realTestCost s c d)^2+(imaginaryTestCost s c d)^2 <
    margin k (untouchedTone s c b) (untouchedTone s c d)

def rawDarkFringe (s : FixedScaleWall.Factor) (c : Point → ℝ) : Prop :=
  Complex.normSq (rawScreen s c 19) < Complex.normSq (rawScreen s c 0)/50 ∧
    Complex.normSq (rawScreen s c 19) < Complex.normSq (rawScreen s c 18) ∧
    Complex.normSq (rawScreen s c 19) < Complex.normSq (rawScreen s c 20)

theorem raw_dark_fringe_from_time_budgets (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (h₀ : timeBudgetPasses s c 0 19 (1/50)) (h₁ : timeBudgetPasses s c 18 19 1)
    (h₂ : timeBudgetPasses s c 20 19 1) : rawDarkFringe s c := by
  have m₀ := raw_margin_from_adverse_time_budget s c 0 19 (1/50) (by norm_num) h₀
  have m₁ := raw_margin_from_adverse_time_budget s c 18 19 1 (by norm_num) h₁
  have m₂ := raw_margin_from_adverse_time_budget s c 20 19 1 (by norm_num) h₂
  unfold rawDarkFringe margin at *
  exact ⟨by linarith only [m₀], by linarith only [m₁], by linarith only [m₂]⟩

theorem raw_dark_fringe_eventually_of_time_budgets (s : ℕ → FixedScaleWall.Factor)
    (c : ℕ → Point → ℝ)
    (h : ∀ᶠ n in atTop, timeBudgetPasses (s n) (c n) 0 19 (1/50) ∧
      timeBudgetPasses (s n) (c n) 18 19 1 ∧ timeBudgetPasses (s n) (c n) 20 19 1) :
    ∀ᶠ n in atTop, rawDarkFringe (s n) (c n) :=
  h.mono fun n hn => raw_dark_fringe_from_time_budgets (s n) (c n) hn.1 hn.2.1 hn.2.2

def tileIllumination (s : FixedScaleWall.Factor) (c : Point → ℝ) (j : ℕ) (x : Tile s) : ℂ :=
  illuminatedWellSource s c j (tileRepresentative s x)

theorem tile_illumination_is_native (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    tileSource s 71 (tileIllumination s c) = illuminatedWellSource s c := by
  funext j x
  have h := native_flight_wrap s c hc (j+1) x
  have hv : signal s c (j+1) (FixedScaleWall.wrap s x) = signal s c (j+1) x :=
    congrArg SlitPlanar.Cell.signal h
  have hm : depthMask s 71 x*depthMask s 71 x = depthMask s 71 x := by
    linear_combination exterior_mask_binary s 71 x
  have hmask : depthMask s 71 (FixedScaleWall.wrap s x) = depthMask s 71 x := by
    simp only [depthMask, FixedScaleWall.wrap_idempotent]
  simp only [tileSource, tileIllumination, tile_representative_wrap, illuminatedWellSource,
    hc, h, hv, hmask, ← mul_assoc, hm]

def accumulatedPrimitive (s : FixedScaleWall.Factor) (f : ℕ → Tile s → ℂ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)+1), tileL2 s (primitive f j)

def primitiveGain (s : FixedScaleWall.Factor) : ℝ :=
  (40*LayeredWall.h^2/(s : ℝ))*(7015/10+1)

private theorem tile_source_primitive (s : FixedScaleWall.Factor) (f : ℕ → Tile s → ℂ) :
    primitive (tileSource s 71 f) = tileSource s 71 (primitive f) := by
  funext j x
  simp only [primitive, Finset.sum_apply, tileSource, Finset.mul_sum]

/-- Time integration gains one power of pitch. Work past the exact
last detector event can be omitted, and its last weight is retained. -/
theorem raw_drive_primitive_gain_before (s : FixedScaleWall.Factor) (y : ℤ)
    (f : ℕ → Tile s → ℂ) (H : ℕ) (hH : H ≤ 7015*(s : ℕ))
    (hgate : ∀ j > H, ∀ x ∈ detectorSites s y, screenedWeight s y j x = 0) :
    ‖driveRecord s y (depthMask s 71) (tileSource s 71 f)‖ ≤
      primitiveGain s*(∑ j ∈ Finset.range (H+1), tileL2 s (primitive f j)) := by
  let N := 7015*(s : ℕ)
  let P := ∑ j ∈ Finset.range (H+1), tileL2 s (primitive f j)
  let G := 40*(s : ℝ)*LayeredWall.h*P
  let U j x := response (depthMask s 71) (tileSource s 71 (primitive f)) (j+1) x
  have hs : (0:ℝ) < s := by exact_mod_cast s.pos
  have hh : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  have hline (j : ℕ) (hj : j ≤ H) :
      (∑ x ∈ detectorSites s y, ‖U j x‖) ≤ G := by
    refine (screen_line_l2_bound s y (primitive f) (j+1)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
        (fun _ _ _ => tileL2_nonneg _ _)) (by positivity)
  have hweighted (j : ℕ) (hj : j ≤ H) (W : ℝ) (hW : 0 ≤ W)
      (h : ∀ x ∈ detectorSites s y, ‖receiverDifference s y j x‖ ≤ W) :
      ‖∑ x ∈ detectorSites s y, receiverDifference s y j x*U j x‖ ≤ W*G := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ detectorSites s y, W*‖U j x‖ := by
        apply Finset.sum_le_sum
        intro x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hline j hj) hW
  rw [drive_as_tested_primitive, tile_source_primitive]
  change ‖∑ j ∈ Finset.range (N+1), ∑ x ∈ detectorSites s y,
    receiverDifference s y j x*U j x‖ ≤ _
  have htruncate :
      (∑ j ∈ Finset.range (H+1), ∑ x ∈ detectorSites s y, receiverDifference s y j x*U j x) =
        ∑ j ∈ Finset.range (N+1), ∑ x ∈ detectorSites s y, receiverDifference s y j x*U j x := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hH))
    intro j _ hj
    have hlate : H < j := by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hj
    apply Finset.sum_eq_zero
    intro x hx
    simp only [receiverDifference, hgate j hlate x hx, hgate (j+1) (by omega) x hx,
      sub_self, zero_mul]
  rw [← htruncate, Finset.sum_range_succ]
  refine (norm_add_le _ _).trans ?_
  have hinner : ‖∑ j ∈ Finset.range H, ∑ x ∈ detectorSites s y,
      receiverDifference s y j x*U j x‖ ≤ (H : ℝ)*(LayeredWall.h/((s : ℝ)^3*10)*G) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range H, LayeredWall.h/((s : ℝ)^3*10)*G := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact hweighted j hj'.le _ (by positivity)
          (fun x _ => receiver_difference_bound s y j x (hj'.trans_le hH))
      _ = _ := by simp
  have hterminal := hweighted H le_rfl (LayeredWall.h/(s : ℝ)^2) (by positivity)
    (fun x hx => by
      rw [receiverDifference, hgate (H+1) (Nat.lt_succ_self H) x hx, sub_zero,
        screenedWeight, ite_eq_left hH]
      exact detector_weight_le s y _)
  refine (add_le_add hinner hterminal).trans ?_
  have hN : (N : ℝ) = 7015*(s : ℝ) := by simp [N]
  have hG : 0 ≤ G := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tileL2_nonneg _ _)
  calc
    _ ≤ (N : ℝ)*(LayeredWall.h/((s : ℝ)^3*10)*G)+LayeredWall.h/(s : ℝ)^2*G :=
      add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (mul_nonneg (by positivity) hG))
        le_rfl
    _ = _ := by
      rw [hN]
      unfold G primitiveGain
      change _ = _*P
      field_simp

theorem raw_drive_primitive_gain (s : FixedScaleWall.Factor) (y : ℤ) (f : ℕ → Tile s → ℂ) :
    ‖driveRecord s y (depthMask s 71) (tileSource s 71 f)‖ ≤
      primitiveGain s*accumulatedPrimitive s f := by
  exact raw_drive_primitive_gain_before s y f _ le_rfl
    (fun _ hlate _ _ => ite_eq_right (not_le.mpr hlate))

def illuminationBound (s : FixedScaleWall.Factor) (c : Point → ℝ) : ℝ :=
  primitiveGain s*accumulatedPrimitive s (tileIllumination s c)

theorem illumination_tone_le_primitive_bound (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    ‖illuminationTone s c y‖ ≤ illuminationBound s c := by
  have h := raw_drive_primitive_gain s y (tileIllumination s c)
  rw [tile_illumination_is_native s c hc] at h
  exact h

theorem illumination_tone_le_gated_primitive_bound (s : FixedScaleWall.Factor)
    (c : Point → ℝ) (y : ℤ) (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x)
    (H : ℕ) (hH : H ≤ 7015*(s : ℕ))
    (hgate : ∀ j > H, ∀ x ∈ detectorSites s y,
      (39*(s : ℝ)+Real.sqrt ((100*(s : ℝ))^2+(x.1 : ℝ)^2))/
          FixedScaleWall.groupSpeed s+7*(s : ℝ) ≤ (j : ℝ)*LayeredWall.h) :
    ‖illuminationTone s c y‖ ≤
      primitiveGain s*(∑ j ∈ Finset.range (H+1), tileL2 s (primitive (tileIllumination s c) j)) := by
  have h := raw_drive_primitive_gain_before s y (tileIllumination s c) H hH (fun j hj x hx => by
    unfold screenedWeight
    split
    · exact detector_zero_after_window s y j x (hgate j hj x hx)
    · rfl)
  rw [tile_illumination_is_native s c hc] at h
  exact h

theorem raw_margin_lower_bound (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ)
    (k : ℝ) (hk : 0 ≤ k) (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    margin k (untouchedTone s c b) (untouchedTone s c d)+signedIllumination s c b d k-
      (illuminationBound s c)^2 ≤ margin k (rawScreen s c b) (rawScreen s c d) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (illumination_tone_le_primitive_bound s c d hc) 2
  rw [← Complex.normSq_eq_norm_sq] at h
  rw [raw_margin_illumination_identity]
  linarith only [h, mul_nonneg hk (Complex.normSq_nonneg (illuminationTone s c b))]

/-- A verified signed reserve throughout refinement keeps the full
one-history raw margin strictly positive. No comparison shot enters
either side of the inequality. -/
theorem raw_margin_survives_refinement (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ)
    (b d : ℤ) (k : ℝ) (hk : 0 ≤ k)
    (hc : ∀ n x, c n (FixedScaleWall.wrap (s n) x) = c n x)
    (h : ∀ᶠ n in atTop, (illuminationBound (s n) (c n))^2 <
      margin k (untouchedTone (s n) (c n) b) (untouchedTone (s n) (c n) d)+
        signedIllumination (s n) (c n) b d k) :
    ∀ᶠ n in atTop, 0 < margin k (rawScreen (s n) (c n) b) (rawScreen (s n) (c n) d) := by
  filter_upwards [h] with n hn
  exact (sub_pos.mpr hn).trans_le (raw_margin_lower_bound (s n) (c n) b d k hk (hc n))

end
end YoungInterference.IlluminatedFringeBudget
