/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredEquilibrium
import LeanYoungInterferenceDerivation.CenteredEnergy

/-! # Certificates for the direct layered-wall screen -/
namespace YoungInterference.LayeredWall

open SlitSheet
open LeanEinstein.Stage1.InfiniteDynamics
open scoped BigOperators

noncomputable section

def bothTone (y : ℤ) : ℂ := rawScreen true true (equilibrium true true) y

theorem input_is_nonzero (l r : Bool) (y : ℤ) :
    (flight l r (equilibrium l r) 1 (y,31)).signal = (1/20 : ℂ) := by
  norm_num [flight, history, start, incident, depth]


/-- The illuminated periodic preparation satisfies the variational step
at every layer, including both material fields on the occupied planes. -/
theorem flight_variational (l r : Bool) (n : ℕ) :
    let q := flight l r (equilibrium l r)
    Step h (embed (q n)) (embed (q (n+1))) (embed (q (n+2))) := by
  change Step h (embed (flight l r (equilibrium l r) n))
    (embed (flight l r (equilibrium l r) (n+1))) _
  have hn : flight l r (equilibrium l r) (n+2) =
      step h (flight l r (equilibrium l r) n) (flight l r (equilibrium l r) (n+1)) := rfl
  rw [hn, ← next_is_native]
  exact next_step _ _ _

def leftTone (y : ℤ) : ℂ := rawScreen true false (equilibrium true false) y

def rightTone (y : ℤ) : ℂ := rawScreen false true (equilibrium false true) y

def directPower (y : ℤ) : ℝ := normalizedPower (bothTone y) (leftTone y) (rightTone y)

def samples (l r : Bool) (radius : Point → ℝ) (y : ℤ) (n : ℕ) : ℂ :=
  (flight l r radius (n+1) (y,170)).signal

def estimate (y : ℤ) (sample : ℕ → ℂ) : ℂ :=
  (h : ℂ) * ∑ n ∈ Finset.range 7016, (window y (n*h) : ℂ) *
    (phasor (carrierFrequency*(n*h)) * sample n)

private theorem phasor_unit (t : ℝ) : ‖phasor t‖ = 1 := by
  have hp := normSq_phasor t
  rw [Complex.normSq_eq_norm_sq] at hp
  nlinarith [norm_nonneg (phasor t)]

/-- Pointwise enclosures for the live samples transfer to the same weighted
sum computed by the raw detector. No other history is subtracted. -/
theorem screen_enclosure (l r : Bool) (radius : Point → ℝ) (y : ℤ)
    (q : ℕ → ℂ) (eps : ℕ → ℝ)
    (herr : ∀ n ∈ Finset.range 7016, ‖samples l r radius y n - q n‖ ≤ eps n) :
    ‖rawScreen l r radius y - estimate y q‖ ≤
      h * ∑ n ∈ Finset.range 7016, window y (n*h)*eps n := by
  have hh : 0 ≤ h := by norm_num [h]
  unfold rawScreen estimate
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    phasor_unit, one_mul, abs_of_nonneg (by unfold window; positivity)]
  exact mul_le_mul_of_nonneg_left (herr n hn) (by unfold window; positivity)

theorem direct_profile_bound (y : ℤ) (θ : ℝ)
    (hd : 0 < Complex.normSq (leftTone y) + Complex.normSq (rightTone y)) :
    |directPower y - (1 + Real.cos θ)| ≤
      (‖bothTone y-(leftTone y+rightTone y)‖ *
        (2*‖leftTone y+rightTone y‖+‖bothTone y-(leftTone y+rightTone y)‖) +
        phaseResidual (leftTone y) (rightTone y) θ) /
      (Complex.normSq (leftTone y) + Complex.normSq (rightTone y)) :=
  direct_young_error _ _ _ _ hd

/-- Bounds on one raw both-open history suffice to certify a local dark
fringe below 2% of the central power. The hypotheses are enclosure targets,
not measured readings taken as facts about the exact history. -/
theorem raw_minimum_from_enclosures
    (hc : (68/1000 : ℝ) ≤ ‖bothTone 0‖)
    (hd : ‖bothTone 19‖ ≤ (93/10000 : ℝ))
    (hl : (108/10000 : ℝ) ≤ ‖bothTone 18‖)
    (hr : (96/10000 : ℝ) ≤ ‖bothTone 20‖) :
    Complex.normSq (bothTone 19) < Complex.normSq (bothTone 18) ∧
    Complex.normSq (bothTone 19) < Complex.normSq (bothTone 20) ∧
    Complex.normSq (bothTone 19) < Complex.normSq (bothTone 0)/50 := by
  simp only [Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩
  · exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) (by decide)
  · exact pow_lt_pow_left₀ (by linarith) (norm_nonneg _) (by decide)
  · have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 68/1000) hc 2
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hd 2
    norm_num at h₀ h₁
    linarith

/-- Subtracting independent position boxes in the old recurrence cannot
recover the time correlation even for the spatially constant free mode. -/
def boxRadius (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => a
  | n+2 => 2*boxRadius a (n+1) + boxRadius a n

theorem boxRadius_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ boxRadius a n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact ha
  | more n h₀ h₁ => simpa only [boxRadius] using add_nonneg (mul_nonneg (by norm_num) h₁) h₀

theorem boxRadius_lower (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    2^n*a ≤ boxRadius a (n+1) := by
  induction n with
  | zero => simp [boxRadius]
  | succ n ih =>
    calc
      2^(n+1)*a = 2*(2^n*a) := by ring
      _ ≤ 2*boxRadius a (n+1) := by linarith
      _ ≤ boxRadius a (n+2) := by
        rw [boxRadius]
        linarith [boxRadius_nonneg a ha n]


set_option maxRecDepth 4096 in
theorem plain_box_misses_precision : (1/10000 : ℝ) < boxRadius (1/10^48) 201 := by
  have hb : (2:ℝ)^200*(1/10^48) ≤ boxRadius (1/10^48) 201 :=
    boxRadius_lower (1/10^48) (by positivity) 200
  have hnum : (1/10000 : ℝ) < 2^200*(1/10^48) := by norm_num
  exact hnum.trans_le hb

/-- Retaining the displacement and increment jointly gives linear error
growth for the free constant mode, in place of the independent position boxes. -/
theorem increment_enclosure (x v x₀ v₀ : ℝ) (a b : ℝ) (n : ℕ)
    (hx : |x-x₀| ≤ a) (hv : |v-v₀| ≤ b) :
    |(x+n*v)-(x₀+n*v₀)| ≤ a+n*b := by
  rw [show (x+(n:ℝ)*v)-(x₀+(n:ℝ)*v₀) = (x-x₀)+(n:ℝ)*(v-v₀) by ring]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)

open scoped RealInnerProductSpace in
/-- The energy method carries an operator-drift term when the reference
changes as the wall and incoming wave interact. -/
theorem changing_reference_energy
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B : V →ₗ[ℝ] V) (hs : Centered.symmetric A) (a b c r : V)
    (he : (c-b)-(b-a) = r-A b) :
    Centered.energy B b c - Centered.energy A a b =
      ⟪c-a, r⟫ + ⟪c, B b - A b⟫ := by
  have hd : Centered.energy B b c - Centered.energy A b c = ⟪c, B b - A b⟫ := by
    rw [inner_sub_right]
    unfold Centered.energy
    ring
  calc
    _ = (Centered.energy B b c - Centered.energy A b c) +
        (Centered.energy A b c - Centered.energy A a b) := by ring
    _ = _ := by rw [hd, Centered.energy_step A hs _ _ _ _ he, add_comm]

end
end YoungInterference.LayeredWall
