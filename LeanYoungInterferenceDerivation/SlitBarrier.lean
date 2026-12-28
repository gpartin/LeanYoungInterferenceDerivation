/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.Native

/-! # Positive real χ walls and the first transverse arrival -/

namespace YoungInterference.SlitBarrier

noncomputable section
open Native Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

/-- A real χ layer with one common orientation and arbitrary site magnitude. -/
def axial {N : ℕ} (a : Torus N → ℝ) : Layer N :=
  fun x j => if j = 0 then a x else 0

private theorem axial_density {N : ℕ} (a : Torus N → ℝ) (x : Torus N) :
    radiusSq (axial a x) = (a x)^2 := by
  simp [radiusSq, axial]

private theorem equilibrium_at {N : ℕ} (h : ℝ) (a : Torus N → ℝ) (hh : h ≠ 0)
    (fixed : layerStep h (axial a) (axial a) = axial a) (x : Torus N) :
    (3*((a x)^2-19^2)^5/19^8)*a x +
      2*∑ d : C19Neighbor, c19Weight d*(a x-a (shift x d)) = 0 := by
  have he := congrFun (congrFun fixed x) 0
  simp only [layerStep, axial_density, well, laplace, axial, ite_true] at he
  have hp : h^2 *
      ((3*((a x)^2-19^2)^5/19^8)*a x +
        2*∑ d : C19Neighbor, c19Weight d*(a x-a (shift x d))) = 0 := by
    linarith [he]
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hh)

/-- A finite periodic static barrier cannot be built just by varying a
positive real χ magnitude on the Ψ-zero slice. The exact well and spring
force have the same strict sign at any extreme beyond the vacuum value. -/
theorem fixed_positive_axial {N : ℕ} [NeZero N] (h : ℝ) (a : Torus N → ℝ)
    (hh : h ≠ 0) (positive : ∀ x, 0 < a x)
    (fixed : layerStep h (axial a) (axial a) = axial a) (x : Torus N) :
    a x = 19 := by
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hlow : 19 ≤ a lo := by
    by_contra! hab
    have ha := positive lo
    have hsq : (a lo)^2 - 19^2 < 0 := by nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < 19+a lo)]
    have hpow := (Odd.pow_neg_iff (show Odd (5:ℕ) by decide)).2 hsq
    have hr : (3*((a lo)^2-19^2)^5/19^8)*a lo < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hpow)
        (by norm_num)) ha
    have hs : (∑ d : C19Neighbor, c19Weight d*(a lo-a (shift lo d))) ≤ 0 :=
      Finset.sum_nonpos fun d _ => mul_nonpos_of_nonneg_of_nonpos (c19_weight_positive d).le
        (sub_nonpos.mpr (hlo _ (Finset.mem_univ _)))
    linarith [equilibrium_at h a hh fixed lo]
  have hhigh : a hi ≤ 19 := by
    by_contra! hab
    have ha := positive hi
    have hsq : 0 < (a hi)^2 - 19^2 := by
      nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < a hi+19)]
    have hr : 0 < (3*((a hi)^2-19^2)^5/19^8)*a hi := by positivity
    have hs : 0 ≤ (∑ d : C19Neighbor, c19Weight d*(a hi-a (shift hi d))) :=
      Finset.sum_nonneg fun d _ => mul_nonneg (c19_weight_positive d).le
        (sub_nonneg.mpr (hhi _ (Finset.mem_univ _)))
    linarith [equilibrium_at h a hh fixed hi]
  exact le_antisymm ((hhi _ (Finset.mem_univ _)).trans hhigh)
    (hlow.trans (hlo _ (Finset.mem_univ _)))

/-- The static obstruction applies directly to the native, complex-field
V3.7 update when the preparation lies on this real axial slice. -/
theorem native_static_positive_wall {N : ℕ} [NeZero N] (h : ℝ) (a : Torus N → ℝ)
    (hh : h ≠ 0) (positive : ∀ x, 0 < a x)
    (fixed : next h (lift (axial a)) (lift (axial a)) = lift (axial a))
    (x : Torus N) : a x = 19 := by
  rw [lift_next] at fixed
  apply fixed_positive_axial h a hh positive _ x
  funext y j
  let z : CubicSite := fun i => ((y i).val : ℤ)
  have hz : wrap z = y := by
    funext i
    change (((y i).val : ℤ) : ZMod N) = y i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have he := congrFun (congrFun (congrArg (fun q : Field => q.chi) fixed) z) j
  simp only [lift, hz] at he
  exact_mod_cast he

/-- At a site whose current transverse field is zero, the local restoring
well contributes exactly zero to its first transverse arrival. -/
theorem quiet_transverse_step {N : ℕ} (h : ℝ) (p q : Layer N) (x : Torus N)
    (hp : p x 1 = 0) (hq : q x 1 = 0) :
    layerStep h p q x 1 = 2*h^2*∑ d : C19Neighbor, c19Weight d*q (shift x d) 1 := by
  simp only [layerStep, hp, hq, laplace, zero_sub, mul_zero, sub_zero, zero_add,
    mul_neg, Finset.sum_neg_distrib]
  ring

/-- The first arrival two hops away is independent of the complete radial
profile, including the radial wall and its two openings. This is an exact
nonlinear identity in the invariant zero-Ψ real slice. -/
theorem two_hop_arrival {N : ℕ} (h : ℝ) (p q : Layer N) (x : Torus N)
    (hp : ∀ y, p y 1 = 0) (hx : q x 1 = 0)
    (hquiet : ∀ d : C19Neighbor, q (shift x d) 1 = 0) :
    layers h p q 3 x 1 =
      2*h^2*∑ d : C19Neighbor, c19Weight d*
        (2*h^2*∑ e : C19Neighbor, c19Weight e*q (shift (shift x d) e) 1) := by
  have hstep : layerStep h p q x 1 = 0 := by
    rw [quiet_transverse_step h p q x (hp x) hx]
    simp only [hquiet, mul_zero, Finset.sum_const_zero]
  change layerStep h q (layerStep h p q) x 1 = _
  rw [quiet_transverse_step h q (layerStep h p q) x hx hstep]
  simp only [quiet_transverse_step h p q _ (hp _) (hquiet _)]

end
end YoungInterference.SlitBarrier
