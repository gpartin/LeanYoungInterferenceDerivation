/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredScreen

/-! # Error representation for a receiver on a centered history -/
namespace YoungInterference.ReceiverAdjoint

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def increment (u : ℕ → V) (n : ℕ) : V :=
  u (n+2) - (2 : ℝ) • u (n+1) + u n

def linearDefect (a : ℕ → V →ₗ[ℝ] V) (u : ℕ → V) (n : ℕ) : V :=
  increment u n + a n (u (n+1))

def nativeDefect (force : V → V) (u : ℕ → V) (n : ℕ) : V :=
  increment u n + force (u (n+1))

def forceRemainder (force : V → V) (a : V →ₗ[ℝ] V) (q u : V) : V :=
  force u - force q - a (u-q)

def flux (dual error : ℕ → V) (n : ℕ) : ℝ :=
  ⟪dual n, error (n+1)⟫ - ⟪dual (n+1), error n⟫

theorem flux_step (a adj : ℕ → V →ₗ[ℝ] V)
    (hadj : ∀ n x y, ⟪x, a n y⟫ = ⟪adj n x, y⟫)
    (dual error : ℕ → V) (n : ℕ) :
    flux dual error (n+1) - flux dual error n =
      ⟪dual (n+1), linearDefect a error n⟫ -
        ⟪linearDefect adj dual n, error (n+1)⟫ := by
  simp only [flux, linearDefect, increment, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hadj]
  ring

theorem flux_sum (a adj : ℕ → V →ₗ[ℝ] V)
    (hadj : ∀ n x y, ⟪x, a n y⟫ = ⟪adj n x, y⟫)
    (dual error : ℕ → V) (N : ℕ) :
    (∑ n ∈ Finset.range N, ⟪linearDefect adj dual n, error (n+1)⟫) =
      flux dual error 0 - flux dual error N +
        ∑ n ∈ Finset.range N, ⟪dual (n+1), linearDefect a error n⟫ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    linarith [flux_step a adj hadj dual error N]

theorem error_defect (force : V → V) (a : ℕ → V →ₗ[ℝ] V)
    (u q : ℕ → V) (n : ℕ) :
    linearDefect a (fun j => u j - q j) n =
      nativeDefect force u n - nativeDefect force q n -
        forceRemainder force (a n) (q (n+1)) (u (n+1)) := by
  simp only [linearDefect, nativeDefect, forceRemainder, increment, smul_sub]
  abel

/-- The receiver's error is expressed by defects integrated against its
backward weights. The weights may be approximate if their defect is kept. -/
theorem receiver_error_identity (force : V → V) (a adj : ℕ → V →ₗ[ℝ] V)
    (hadj : ∀ n x y, ⟪x, a n y⟫ = ⟪adj n x, y⟫)
    (u q dual load : ℕ → V) (N : ℕ)
    (hu : ∀ n ∈ Finset.range N, nativeDefect force u n = 0)
    (hN : dual N = 0) (hN' : dual (N+1) = 0) :
    let error := fun j => u j - q j
    (∑ n ∈ Finset.range N, ⟪load n, error (n+1)⟫) =
      flux dual error 0 +
        ∑ n ∈ Finset.range N,
          (⟪load n - linearDefect adj dual n, error (n+1)⟫ -
            ⟪dual (n+1), nativeDefect force q n +
              forceRemainder force (a n) (q (n+1)) (u (n+1))⟫) := by
  dsimp only
  let error : ℕ → V := fun j => u j - q j
  have hsplit : ∀ n ∈ Finset.range N,
      ⟪load n, error (n+1)⟫ = ⟪linearDefect adj dual n, error (n+1)⟫ +
        ⟪load n - linearDefect adj dual n, error (n+1)⟫ := by
    intro n _
    rw [inner_sub_left]
    ring
  have hdef : ∀ n ∈ Finset.range N, ⟪dual (n+1), linearDefect a error n⟫ =
      -⟪dual (n+1), nativeDefect force q n +
        forceRemainder force (a n) (q (n+1)) (u (n+1))⟫ := by
    intro n hn
    unfold error
    rw [error_defect, hu n hn, zero_sub]
    simp [inner_sub_right, inner_add_right]
    ring
  have hflux : flux dual error N = 0 := by simp [flux, hN, hN']
  change (∑ n ∈ Finset.range N, ⟪load n, error (n+1)⟫) = _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, flux_sum a adj hadj,
    hflux, sub_zero, Finset.sum_congr rfl hdef, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring


/-- Norm budget with both the forward and the backward computational defects.
A verified nonlinear tube may bound the last term without changing the
receiver or requiring a separate blocked-wall history. -/
theorem receiver_error_bound (force : V → V) (a adj : ℕ → V →ₗ[ℝ] V)
    (hadj : ∀ n x y, ⟪x, a n y⟫ = ⟪adj n x, y⟫)
    (u q dual load : ℕ → V) (N : ℕ)
    (hu : ∀ n ∈ Finset.range N, nativeDefect force u n = 0)
    (hN : dual N = 0) (hN' : dual (N+1) = 0) :
    let error := fun j => u j - q j
    |∑ n ∈ Finset.range N, ⟪load n, error (n+1)⟫| ≤
      |flux dual error 0| +
        ∑ n ∈ Finset.range N,
          (‖load n - linearDefect adj dual n‖ * ‖error (n+1)‖ +
            ‖dual (n+1)‖ * (‖nativeDefect force q n‖ +
              ‖forceRemainder force (a n) (q (n+1)) (u (n+1))‖)) := by
  dsimp only
  rw [receiver_error_identity force a adj hadj u q dual load N hu hN hN']
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (abs_sub ..).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))


/-- A linear Green-function bound can close the nonlinear tube by induction.
The local quadratic bound is used only after the earlier layer is enclosed. -/
theorem tube_from_green (force : V → V) (a : ℕ → V →ₗ[ℝ] V)
    (u q : ℕ → V) (N : ℕ) (radius seed : ℝ)
    (gain defect curvature : ℕ → ℝ) (green : ℕ → ℕ → ℝ)
    (hseed₀ : ‖u 0-q 0‖ ≤ radius) (hseed₁ : ‖u 1-q 1‖ ≤ radius)
    (hseed : ‖u 0-q 0‖ + ‖u 1-q 1‖ ≤ seed)
    (hg : ∀ j, 0 ≤ gain j) (hw : ∀ j n, 0 ≤ green j n)
    (hgreen : ∀ (e : ℕ → V) j, j ≤ N →
      ‖e j‖ ≤ gain j * (‖e 0‖ + ‖e 1‖) +
        ∑ n ∈ Finset.range (j-1), green j n * ‖linearDefect a e n‖)
    (hexact : ∀ n < N, nativeDefect force u n = 0)
    (hdefect : ∀ n < N, ‖nativeDefect force q n‖ ≤ defect n)
    (hcurve : ∀ n < N, ∀ x, ‖x-q (n+1)‖ ≤ radius →
      ‖forceRemainder force (a n) (q (n+1)) x‖ ≤ curvature n * radius^2)
    (hbudget : ∀ j, 2 ≤ j → j ≤ N →
      gain j * seed + ∑ n ∈ Finset.range (j-1),
        green j n * (defect n + curvature n * radius^2) ≤ radius) :
    ∀ j ≤ N, ‖u j-q j‖ ≤ radius := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj₂ : 2 ≤ j
    · let e : ℕ → V := fun i => u i-q i
      change ‖e j‖ ≤ radius
      apply (hgreen e j hj).trans
      apply le_trans _ (hbudget j hj₂ hj)
      apply add_le_add (mul_le_mul_of_nonneg_left hseed (hg j))
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n+1 < j := by
        have hh := Finset.mem_range.mp hn
        omega
      have hhN : n < N := by omega
      have he := ih (n+1) hn' (by omega)
      apply mul_le_mul_of_nonneg_left _ (hw j n)
      unfold e
      rw [error_defect, hexact n hhN, zero_sub]
      exact (norm_sub_le _ _).trans (by
        rw [norm_neg]
        exact add_le_add (hdefect n hhN) (hcurve n hhN _ he))
    · have he : j = 0 ∨ j = 1 := by omega
      rcases he with rfl | rfl
      · exact hseed₀
      · exact hseed₁

/-- A shared position error in the two initial layers is paired with the
difference of the dual layers. Any additional initial increment is separate. -/
theorem initial_common_error (dual error : ℕ → V) (base extra : V)
    (h₀ : error 0 = base + extra) (h₁ : error 1 = base) :
    flux dual error 0 =
      ⟪dual 0 - dual 1, base⟫ - ⟪dual 1, extra⟫ := by
  simp only [flux, Nat.zero_add, h₀, h₁, inner_sub_left, inner_add_right]
  ring


/-- Real-component roundoff bounds pair with the absolute coordinate sum of
the backward state. The paired estimate does not replace it by a grid-size factor. -/
theorem coordinate_pairing_bound {I : Type*} [Fintype I]
    (a b : EuclideanSpace ℝ I) (radius : ℝ) (hb : ∀ i, |b i| ≤ radius) :
    |⟪a,b⟫| ≤ (∑ i, |a i|)*radius := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [Real.inner_apply, abs_mul, mul_comm] using
    mul_le_mul_of_nonneg_left (hb i) (abs_nonneg (a i))


/-- Exact curvature bound for the V3.7 well factor in the density variable.
The interval covers the positive density of the measured flight and a
neighborhood. It is a force bound, independent of any screen measurement. -/
theorem well_density_remainder (x y : ℝ)
    (hx : |x-361| ≤ 361) (hy : |y-361| ≤ 361) :
    |3*(x-361)^5/19^8 - 3*(y-361)^5/19^8 -
      (15*(y-361)^4/19^8)*(x-y)| ≤ (30/361)*(x-y)^2 := by
  let a : ℝ := x-361
  let b : ℝ := y-361
  have ha₀ : |a| ≤ 361 := hx
  have hb₀ : |b| ≤ 361 := hy
  have ha₂ := pow_le_pow_left₀ (abs_nonneg a) ha₀ 2
  have ha₃ := pow_le_pow_left₀ (abs_nonneg a) ha₀ 3
  have hb₂ := pow_le_pow_left₀ (abs_nonneg b) hb₀ 2
  have hb₃ := pow_le_pow_left₀ (abs_nonneg b) hb₀ 3
  have h1 : |a^3| ≤ (361:ℝ)^3 := by simpa only [abs_pow] using ha₃
  have h2 : |2*a^2*b| ≤ 2*(361:ℝ)^3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), pow_succ (361:ℝ) 2]
    calc
      2 * |a|^2 * |b| = 2 * (|a|^2 * |b|) := by ring
      _ ≤ 2*(361^2*361) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha₂ hb₀ (abs_nonneg _) (by positivity)) (by norm_num)
  have h3 : |3*a*b^2| ≤ 3*(361:ℝ)^3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), pow_succ (361:ℝ) 2]
    calc
      3 * |a| * |b|^2 = 3 * (|b|^2 * |a|) := by ring
      _ ≤ 3*(361^2*361) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb₂ ha₀ (abs_nonneg _) (by positivity)) (by norm_num)
  have h4 : |4*b^3| ≤ 4*(361:ℝ)^3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left hb₃ (by norm_num)
  have hsum : |a^3+2*a^2*b+3*a*b^2+4*b^3| ≤ 10*(361:ℝ)^3 := by
    linarith [abs_add_le (a^3+2*a^2*b+3*a*b^2) (4*b^3),
      abs_add_le (a^3+2*a^2*b) (3*a*b^2), abs_add_le (a^3) (2*a^2*b)]
  have he : 3*(x-361)^5/19^8 - 3*(y-361)^5/19^8 -
      (15*(y-361)^4/19^8)*(x-y) =
        ((3/19^8)*(x-y)^2)*(a^3+2*a^2*b+3*a*b^2+4*b^3) := by
    dsimp [a,b]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3/(19:ℝ)^8)*(x-y)^2)]
  calc
    _ ≤ ((3/19^8)*(x-y)^2)*(10*361^3) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end

namespace LayeredReadout

open YoungInterference.LayeredWall SlitSheet

noncomputable section

def receiverWeight (y : ℤ) (n : ℕ) : ℂ :=
  (h : ℂ) * (window y (n*h) : ℂ) * phasor (carrierFrequency*(n*h))

theorem estimate_as_weights (y : ℤ) (q : ℕ → ℂ) :
    estimate y q = ∑ n ∈ Finset.range 7016, receiverWeight y n*q n := by
  simp [estimate, receiverWeight, Finset.mul_sum, mul_assoc]

private theorem quadratures (times : Finset ℕ) (u q w : ℕ → ℂ) :
    (∑ n ∈ times, w n*(u n-q n)).re =
      (∑ n ∈ times, ((w n).re*(u n-q n).re-(w n).im*(u n-q n).im)) ∧
    (∑ n ∈ times, w n*(u n-q n)).im =
      (∑ n ∈ times, ((w n).re*(u n-q n).im+(w n).im*(u n-q n).re)) := by
  simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]

/-- These are the two sources for a backward computation of the raw
receiver. The signal comes solely from the same illuminated history. -/
theorem raw_error_quadratures (l r : Bool) (radius : Point → ℝ) (y : ℤ)
    (q : ℕ → ℂ) :
    let err := fun n => samples l r radius y n-q n
    let w := receiverWeight y
    (rawScreen l r radius y-estimate y q).re =
      (∑ n ∈ Finset.range 7016, ((w n).re*(err n).re-(w n).im*(err n).im)) ∧
    (rawScreen l r radius y-estimate y q).im =
      (∑ n ∈ Finset.range 7016, ((w n).re*(err n).im+(w n).im*(err n).re)) := by
  have hr : rawScreen l r radius y = estimate y (samples l r radius y) := by
    unfold rawScreen estimate samples
    rfl
  dsimp only
  rw [hr, estimate_as_weights, estimate_as_weights, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact quadratures _ _ _ _


end
end LayeredReadout
end YoungInterference.ReceiverAdjoint
