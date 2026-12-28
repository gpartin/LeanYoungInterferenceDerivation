/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitRetardedSource
import LeanYoungInterferenceDerivation.SlitScreenTransfer

/-! # Local time filters for the exact matched aperture contrast -/

namespace YoungInterference.SlitLateArrival

open LiveSlits SlitDirectional SlitRetardedSource SlitScreenTransfer Stage1Native.SharedAction
open scoped BigOperators

noncomputable section

def taps (u v w : ℝ) (a b c : ℂ) : ℂ :=
  a * (u : ℂ) + b * (v : ℂ) + c * (w : ℂ)

theorem final_tap_bound (u v w : ℝ) (a b c : ℂ) :
    ‖c‖ * |w| ≤ ‖taps u v w a b c‖ + (‖a‖ * |u| + ‖b‖ * |v|) := by
  let p := a * (u : ℂ)
  let q := b * (v : ℂ)
  let r := c * (w : ℂ)
  have hr : ‖r‖ ≤ ‖p+q+r‖+‖p+q‖ := by
    calc
      ‖r‖ = ‖p+q+r-(p+q)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have h := hr.trans (add_le_add le_rfl (norm_add_le p q))
  simpa only [p,q,r,taps,norm_mul,Complex.norm_real,Real.norm_eq_abs] using h

private theorem bounded_taps (u v w : ℝ) (a b c : ℂ)
    (h₀ : |u| < 100) (h₁ : |v| < 100) (h₂ : (10^45 : ℝ) < w)
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) (hc : ‖c‖ = 1) :
    (10^44 : ℝ) < ‖taps u v w a b c‖ := by
  have htri := final_tap_bound u v w a b c
  rw [hc, one_mul, abs_of_pos ((by norm_num : (0:ℝ) < 10^45).trans h₂)] at htri
  have hp : ‖a‖ * |u| ≤ 200 := by
    calc
      _ ≤ 2 * |u| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ 200 := by linarith
  have hq : ‖b‖ * |v| ≤ 200 := by
    calc
      _ ≤ 2 * |v| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ ≤ 200 := by linarith
  linarith only [htri,h₂,hp,hq]

@[irreducible] def edgeSample (y : ℤ) (n : ℕ) : ℝ :=
  excess both n (![(-18),y,2] : CubicSite)

def edgeWindow (y : ℤ) (a b c : ℂ) : ℂ :=
  taps (edgeSample y 8) (edgeSample y 9) (edgeSample y 10) a b c

def SpikeBounds (y : ℤ) : Prop :=
  |edgeSample y 8| < 100 ∧ |edgeSample y 9| < 100 ∧ (10^45 : ℝ) < edgeSample y 10

private theorem unit_phasor (θ : ℝ) : ‖phasor θ‖ = 1 := by
  have h := normSq_phasor θ
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (phasor θ)]

/-- A dominant last sample enters every frequency bin of this local
three-sample demodulator, regardless of the frequency selected. -/
theorem three_sample_tone_bound (y : ℤ) (ω : ℝ) (h : SpikeBounds y) :
    (10^44 : ℝ) <
      ‖edgeWindow y (phasor (ω*8/16)) (phasor (ω*9/16)) (phasor (ω*10/16))‖ := by
  rcases h with ⟨h₀,h₁,h₂⟩
  unfold edgeWindow
  exact bounded_taps _ _ _ _ _ _ h₀ h₁ h₂
    (by norm_num [unit_phasor]) (by norm_num [unit_phasor]) (unit_phasor _)

/-- The three-tap smoother 1,2,1 rejects an exactly alternating signal
of constant amplitude. The same taps retain a dominant last sample. -/
theorem alternating_notch_bound (y : ℤ) (h : SpikeBounds y) :
    (10^44 : ℝ) < ‖edgeWindow y 1 2 1‖ := by
  rcases h with ⟨h₀,h₁,h₂⟩
  unfold edgeWindow
  exact bounded_taps _ _ _ _ _ _ h₀ h₁ h₂ (by norm_num) (by norm_num [Complex.norm_two]) (by norm_num)


def sourceRecord (source : ℕ → SlitSheet.Point → ℝ) (x : CubicSite) (times : Finset ℕ)
    (omega normalization : ℝ) : ℂ :=
  (normalization : ℂ) *
    ∑ n ∈ times, Window.phaseWeight omega (1/16) n *
      (retarded source n (SlitSheet.view x) : ℂ)

theorem exact_screen_split (g : Port → Bool) (x : CubicSite) (times : Finset ℕ)
    (omega normalization : ℝ) :
    screenRecord g x times omega normalization =
      sourceRecord (early g) x times omega normalization +
        sourceRecord (late g) x times omega normalization := by
  unfold screenRecord sourceRecord
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have hs : excess g n x = excessSignal g n (SlitSheet.view x) := by
    simp only [excess, excessSignal, signal, SlitSheet.reading_is_sheet]
  rw [hs, split_arrival, Complex.ofReal_add, mul_add]

theorem exact_screen_intensity_error (g : Port → Bool) (x : CubicSite) (times : Finset ℕ)
    (omega normalization : ℝ) :
    let a := sourceRecord (early g) x times omega normalization
    let b := sourceRecord (late g) x times omega normalization
    |Complex.normSq (screenRecord g x times omega normalization) - Complex.normSq a| ≤
      ‖b‖*(2*‖a‖+‖b‖) := by
  dsimp only
  apply LocalDetector.intensity_error _ _ _ (norm_nonneg _)
  rw [exact_screen_split, add_sub_cancel_left]

end
end YoungInterference.SlitLateArrival
