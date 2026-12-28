/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.RefinementDefect

/-! # Native-time variation of the fixed measured Young detector -/
namespace YoungInterference.ReceiverTimeBound

open ExteriorScreen ExteriorStability RefinementDefect SlitSheet

noncomputable section

private theorem wave_angle_bound (s : FixedScaleWall.Factor) :
    0 ≤ FixedScaleWall.waveAngle s ∧ FixedScaleWall.waveAngle s ≤ 8*LayeredWall.h/(s : ℝ) := by
  let k := FixedScaleWall.waveNumber s
  let v := Real.sqrt (24*(1-Real.cos k))
  let z := LayeredWall.h*v/2
  have hs : (0:ℝ) < s := by exact_mod_cast s.pos
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast s.pos
  have hh : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  have hk : 0 ≤ k := by
    unfold k FixedScaleWall.waveNumber FixedScaleWall.spatialPitch LayeredWall.carrierNumber
    positivity
  have hk' : k ≤ 1/(s : ℝ) := by
    unfold k FixedScaleWall.waveNumber FixedScaleWall.spatialPitch LayeredWall.carrierNumber
    exact mul_le_of_le_one_left (by positivity) (by linarith [Real.pi_le_four])
  have hsin := Real.abs_sin_le_abs (x := k/2)
  rw [abs_of_nonneg (show 0 ≤ k/2 by positivity)] at hsin
  have hcos : 1-Real.cos k = 2*(Real.sin (k/2))^2 := by
    nth_rw 1 [show k = 2*(k/2) by ring]
    rw [Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (k/2)]
  have hv : v ≤ 4/(s : ℝ) := by
    have hsin' : (Real.sin (k/2))^2 ≤ (k/2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hksq := pow_le_pow_left₀ hk hk' 2
    have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
    have hsq : v^2 = 24*(1-Real.cos k) := Real.sq_sqrt
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one k)))
    have heq : (4/(s : ℝ))^2 = 16*(1/(s : ℝ))^2 := by ring
    apply (sq_le_sq₀ hv₀ (by positivity)).mp
    rw [hsq, hcos, heq]
    nlinarith only [hsin', hksq]
  have hz₀ : 0 ≤ z := div_nonneg (mul_nonneg hh (Real.sqrt_nonneg _)) (by norm_num)
  have hz : z ≤ 2*LayeredWall.h/(s : ℝ) := by
    unfold z
    calc
      _ ≤ LayeredWall.h*(4/(s : ℝ))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hh) (by norm_num)
      _ = _ := by ring
  have hz₁ : z ≤ 1 := hz.trans ((div_le_self (mul_nonneg (by norm_num) hh) hs₁).trans
    (by norm_num [LayeredWall.h]))
  have ht := Real.arcsin_nonneg.mpr hz₀
  have hsine := Real.mul_le_sin ht (Real.arcsin_le_pi_div_two z)
  rw [Real.sin_arcsin (by linarith) hz₁] at hsine
  change 0 ≤ 2*Real.arcsin z ∧ 2*Real.arcsin z ≤ _
  refine ⟨by positivity, ?_⟩
  calc
    _ = (2/Real.pi*Real.arcsin z)*Real.pi := by field_simp [Real.pi_ne_zero]
    _ ≤ z*Real.pi := mul_le_mul_of_nonneg_right hsine Real.pi_pos.le
    _ ≤ 4*z := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left Real.pi_le_four hz₀
    _ ≤ _ := (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

private def taper (t : ℝ) : ℝ := (max (1-t^2) 0)^2

private theorem taper_clip (t : ℝ) : taper t = (1-(min |t| 1)^2)^2 := by
  by_cases h : |t| ≤ 1
  · rw [taper, min_eq_left h, sq_abs, max_eq_left]
    have hsq := pow_le_pow_left₀ (abs_nonneg t) h 2
    rw [sq_abs] at hsq
    linarith
  · have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (le_of_not_ge h) 2
    rw [sq_abs] at hsq
    rw [taper, min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    norm_num

private theorem taper_unit_interval (t : ℝ) : 0 ≤ taper t ∧ taper t ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h : max (1-t^2) 0 ≤ 1 := max_le (by linarith [sq_nonneg t]) zero_le_one
  simpa only [taper, one_pow] using pow_le_pow_left₀ (le_max_right (1-t^2) 0)
    h 2

private theorem square_lipschitz_unit {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : |a^2-b^2| ≤ 2*|a-b| := by
  rw [show a^2-b^2 = (a+b)*(a-b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha₀ hb₀)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem taper_lipschitz (t u : ℝ) : |taper t-taper u| ≤ 4*|t-u| := by
  let a := min |t| 1
  let b := min |u| 1
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  have ha₂ := pow_le_pow_left₀ ha.1 ha.2 2
  have hb₂ := pow_le_pow_left₀ hb.1 hb.2 2
  have hd : |a-b| ≤ |t-u| := by
    have h := abs_min_sub_min_le_max |t| 1 |u| 1
    exact h.trans (max_le (abs_abs_sub_abs_le_abs_sub _ _) (by simp))
  rw [taper_clip, taper_clip]
  change |(1-a^2)^2-(1-b^2)^2| ≤ _
  calc
    _ ≤ 2*|((1-a^2)-(1-b^2))| :=
      square_lipschitz_unit (by linarith) (by linarith [sq_nonneg a])
        (by linarith) (by linarith [sq_nonneg b])
    _ = 2*|a^2-b^2| := by
      rw [show (1-a^2)-(1-b^2) = -(a^2-b^2) by ring, abs_neg]
    _ ≤ 2*(2*|a-b|) :=
      mul_le_mul_of_nonneg_left (square_lipschitz_unit ha.1 ha.2 hb.1 hb.2) (by norm_num)
    _ ≤ _ := by linarith only [hd]

private theorem phasor_unit (t : ℝ) : ‖phasor t‖ = 1 := by
  have hn := normSq_phasor t
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (phasor t)]

private theorem phasor_lipschitz (a b : ℝ) : ‖phasor a-phasor b‖ ≤ |a-b| := by
  have he : phasor (a-b) = Complex.exp (Complex.I*((a-b : ℝ) : ℂ)) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    apply Complex.ext <;> simp only [phasor, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  have hadd := phasor_add b (a-b)
  rw [show b+(a-b) = a by ring] at hadd
  rw [show phasor a-phasor b = phasor b*(phasor (a-b)-1) by
    rw [mul_sub, mul_one, ← hadd], norm_mul, phasor_unit, one_mul, he]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b))

private theorem weight_increment_bound (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (x : Point) :
    ‖detectorWeight s y (j,x)-detectorWeight s y (j+1,x)‖ ≤
      LayeredWall.h/((s : ℝ)^3*10) := by
  let d := (39*(s : ℝ)+Real.sqrt ((100*(s : ℝ))^2+(x.1 : ℝ)^2))/FixedScaleWall.groupSpeed s
  let edge : ℝ := if 2*|x.1-y*(s : ℤ)| = (s : ℤ) then 1/2 else 1
  let q (n : ℕ) := ((n : ℝ)*LayeredWall.h-d)/(7*(s : ℝ))
  let θ (n : ℕ) := FixedScaleWall.waveAngle s*(n : ℝ)
  let a := LayeredWall.h/(s : ℝ)^2*edge
  have hs : (0:ℝ) < s := by exact_mod_cast s.pos
  have hh : 0 < LayeredWall.h := by norm_num [LayeredWall.h]
  have he : 0 ≤ edge ∧ edge ≤ 1 := by unfold edge; split <;> norm_num
  have hq : |q j-q (j+1)| = LayeredWall.h/(7*(s : ℝ)) := by
    have hq' : q j-q (j+1) = -(LayeredWall.h/(7*(s : ℝ))) := by
      unfold q
      rw [Nat.cast_succ]
      ring
    rw [hq', abs_neg, abs_of_nonneg (by positivity)]
  have hθ : |θ j-θ (j+1)| ≤ 8*LayeredWall.h/(s : ℝ) := by
    obtain ⟨hθ₀,hθ₁⟩ := wave_angle_bound s
    have ht : θ j-θ (j+1) = -FixedScaleWall.waveAngle s := by
      unfold θ
      rw [Nat.cast_succ]
      ring
    simpa only [ht, abs_neg, abs_of_nonneg hθ₀] using hθ₁
  have hew (n : ℕ) : detectorWeight s y (n,x) = (a : ℂ)*
      ((taper (q n) : ℂ)*phasor (θ n)) := by
    unfold detectorWeight a q θ d edge taper
    push_cast
    ring
  rw [hew, hew, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold a; positivity)]
  have hi : ‖(taper (q j) : ℂ)*phasor (θ j)-(taper (q (j+1)) : ℂ)*phasor (θ (j+1))‖ ≤
      4*(LayeredWall.h/(7*(s : ℝ)))+8*LayeredWall.h/(s : ℝ) := by
    rw [show (taper (q j) : ℂ)*phasor (θ j)-(taper (q (j+1)) : ℂ)*phasor (θ (j+1)) =
        ((taper (q j) : ℂ)-(taper (q (j+1)) : ℂ))*phasor (θ j)+
          (taper (q (j+1)) : ℂ)*(phasor (θ j)-phasor (θ (j+1))) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, phasor_unit, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (taper_unit_interval _).1]
    apply add_le_add
    · simpa only [hq] using taper_lipschitz (q j) (q (j+1))
    · exact (mul_le_of_le_one_left (norm_nonneg _) (taper_unit_interval _).2).trans
        ((phasor_lipschitz _ _).trans hθ)
  exact (mul_le_mul_of_nonneg_left hi (by unfold a; positivity)).trans (by
    unfold a
    rw [show 4*(LayeredWall.h/(7*(s : ℝ)))+8*LayeredWall.h/(s : ℝ) =
      ((4/7+8)*LayeredWall.h)/(s : ℝ) by ring]
    have hh' : (4/7+8)*LayeredWall.h ≤ 1/10 := by norm_num [LayeredWall.h]
    calc
      _ ≤ (LayeredWall.h/(s : ℝ)^2*1)*((1/10)/(s : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he.2 (by positivity))
          (div_le_div_of_nonneg_right hh' hs.le) (by positivity) (by positivity)
      _ = _ := by ring)

theorem receiver_difference_bound (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (x : Point)
    (hj : j < 7015*(s : ℕ)) :
    ‖receiverDifference s y j x‖ ≤ LayeredWall.h/((s : ℝ)^3*10) := by
  simpa only [receiverDifference, screenedWeight, ite_eq_left hj.le,
    ite_eq_left (Nat.succ_le_of_lt hj)] using weight_increment_bound s y j x

theorem receiver_terminal_bound (s : FixedScaleWall.Factor) (y : ℤ) (x : Point) :
    ‖receiverDifference s y (7015*(s : ℕ)) x‖ ≤ LayeredWall.h/(s : ℝ)^2 := by
  rw [receiverDifference, screenedWeight, screenedWeight, ite_eq_left (by rfl),
    ite_eq_right (Nat.not_succ_le_self _), sub_zero]
  exact detector_weight_le s y _

/-- A time strictly past the compact detector window contributes zero
by the exact weight, independently of the wave or the wall. -/
theorem detector_zero_after_window (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (x : Point)
    (h : (39*(s : ℝ)+Real.sqrt ((100*(s : ℝ))^2+(x.1 : ℝ)^2))/
      FixedScaleWall.groupSpeed s+7*(s : ℝ) ≤ (j : ℝ)*LayeredWall.h) :
    detectorWeight s y (j,x) = 0 := by
  have hs : (0:ℝ) < s := by exact_mod_cast s.pos
  have hq (d : ℝ) (hd : d+7*(s : ℝ) ≤ (j : ℝ)*LayeredWall.h) :
      max (1-(((j : ℝ)*LayeredWall.h-d)/(7*(s : ℝ)))^2) 0 = 0 := by
    have hr : 1 ≤ ((j : ℝ)*LayeredWall.h-d)/(7*(s : ℝ)) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hr 2
    exact max_eq_right (by linarith)
  unfold detectorWeight
  simp only [hq _ h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Complex.ofReal_zero]

end
end YoungInterference.ReceiverTimeBound
