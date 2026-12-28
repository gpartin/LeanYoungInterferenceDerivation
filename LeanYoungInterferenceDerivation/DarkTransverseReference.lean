/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ExteriorStability

/-! # Ground-state transform of the exact dark transverse stiffness -/
namespace YoungInterference.DarkTransverseReference

open ExteriorStability FixedScaleScreen SlitSheet
open scoped BigOperators

noncomputable section

section Finite
variable {G : Type*} [AddCommGroup G] [Fintype G]

def bondSquare (d : G) (c w : G → ℝ) : ℝ :=
  ∑ x, c x*c (x+d)*(w x-w (x+d))^2

theorem weighted_pair_form (d : G) (c w : G → ℝ) :
    (∑ x, c x*w x*(pairLoad d (fun z => c z*w z) x - pairLoad d c x*w x)) =
      bondSquare d c w := by
  let forward : G → ℝ := fun x => c x*w x*c (x+d)*(w x-w (x+d))
  let backward : G → ℝ := fun x => c x*w x*c (x-d)*(w x-w (x-d))
  let shifted : G → ℝ := fun x => c (x+d)*w (x+d)*c x*(w (x+d)-w x)
  have hback : (∑ x, backward x) = ∑ x, shifted x := by
    have he : (∑ x, backward (x+d)) = ∑ x, backward x :=
      Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
    simpa only [backward, shifted, add_sub_cancel_right] using he.symm
  have hp (x : G) :
      c x*w x*(pairLoad d (fun z => c z*w z) x-pairLoad d c x*w x) = forward x+backward x := by
    unfold pairLoad forward backward
    ring
  simp only [hp, Finset.sum_add_distrib, hback, bondSquare]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by dsimp [forward, shifted]; ring)

theorem weighted_c19_form (a b : G) (c w : G → ℝ) :
    (∑ x, c x*w x*(fullLoad a b (fun z => c z*w z) x-fullLoad a b c x*w x)) =
      4*bondSquare a c w+4*bondSquare b c w+
        bondSquare (a+b) c w+bondSquare (a-b) c w := by
  let f (d : G) (x : G) := c x*w x*(pairLoad d (fun z => c z*w z) x-pairLoad d c x*w x)
  have hp (x : G) :
      c x*w x*(fullLoad a b (fun z => c z*w z) x-fullLoad a b c x*w x) =
        4*f a x+4*f b x+f (a+b) x+f (a-b) x := by
    unfold fullLoad f
    ring
  simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [f, weighted_pair_form]

private theorem weighted_bond_nonneg (d : G) (c w : G → ℝ) (h : ∀ x, 0 ≤ c x) :
    0 ≤ bondSquare d c w := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (mul_nonneg (h x) (h (x+d))) (sq_nonneg _)

end Finite

def darkCoefficient (s : FixedScaleWall.Factor) (c : Point → ℝ) (x : Tile s) : ℝ :=
  (FixedScaleWall.matter s (tileRepresentative s x))^2 +
    LayeredWellProduct.well ((c (tileRepresentative s x))^2)

/-- The static radial coefficient may have either sign at a site. The
complete scalar transverse form about the balanced dark profile is a
positive weighted bond form after dividing by the positive axial
profile. This concerns the dark reference, with the live reciprocal
area and density changes still to be controlled. -/
theorem dark_scalar_stiffness_nonnegative (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) (hlo : ∀ x, 7 ≤ c x)
    (hb : FixedScaleWall.AxiallyBalanced s c) (u : Tile s → ℝ) :
    0 ≤ ∑ x, u x*(2*fullLoad (1,0) (0,1) u x+darkCoefficient s c x*u x) := by
  let p : Tile s → ℝ := fun x => c (tileRepresentative s x)
  let w := fun x => u x/p x
  have hpos (x : Tile s) : 0 < p x := by dsimp only [p]; linarith [hlo (tileRepresentative s x)]
  have hrep (x : Tile s) : tilePoint s (tileRepresentative s x) = x := by
    apply Prod.ext <;> simp [tilePoint, tileRepresentative]
  have hlift (x : Point) : p (tilePoint s x) = c x := by
    simp only [p, tile_representative_wrap, hc]
  have hprod (x : Tile s) : p x*w x = u x := by
    dsimp only [w]
    field_simp [(hpos x).ne']
  have hbal (x : Tile s) : darkCoefficient s c x*p x+2*fullLoad (1,0) (0,1) p x = 0 := by
    have h := periodic_load_is_native (width s) (depth s) p (tileRepresentative s x)
    change bondLoad (fun y => p (tilePoint s y)) (tileRepresentative s x) =
      fullLoad (1,0) (0,1) p (tilePoint s (tileRepresentative s x)) at h
    simp only [hlift, hrep] at h
    rw [← h]
    exact hb (tileRepresentative s x)
  have hlocal (x : Tile s) :
      u x*(2*fullLoad (1,0) (0,1) u x+darkCoefficient s c x*u x) =
        2*(p x*w x*(fullLoad (1,0) (0,1) (fun z => p z*w z) x-
          fullLoad (1,0) (0,1) p x*w x)) := by
    simp only [hprod]
    rw [← hprod x]
    linear_combination (p x*w x^2)*(hbal x)
  simp only [hlocal, ← Finset.mul_sum, weighted_c19_form]
  have e₁ := weighted_bond_nonneg ((1,0) : Tile s) p w (fun x => (hpos x).le)
  have e₂ := weighted_bond_nonneg ((0,1) : Tile s) p w (fun x => (hpos x).le)
  have e₃ := weighted_bond_nonneg (((1,0) : Tile s)+(0,1)) p w (fun x => (hpos x).le)
  have e₄ := weighted_bond_nonneg (((1,0) : Tile s)-(0,1)) p w (fun x => (hpos x).le)
  linarith only [e₁,e₂,e₃,e₄]

end
end YoungInterference.DarkTransverseReference
