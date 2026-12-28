/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ExteriorScreen
import LeanYoungInterferenceDerivation.CenteredEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Stability of the native exterior spring and its screen trace -/
namespace YoungInterference.ExteriorStability

open ExteriorScreen FixedScaleScreen SlitSheet Screen
open scoped BigOperators RealInnerProductSpace

noncomputable section

section Sheet
variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev Grid (G : Type*) := EuclideanSpace ℝ G

def edgePair (d : G) (u v : G → ℝ) : ℝ :=
  ∑ x, (u x-u (x+d))*(v x-v (x+d))

private theorem shift_sum (d : G) (w : G → ℝ) : ∑ x, w (x+d) = ∑ x, w x :=
  Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)

theorem pair_load_form (d : G) (u v : G → ℝ) :
    (∑ x, u x*pairLoad d v x) = edgePair d u v := by
  have hshift : (∑ x, u (x+d)*v x) = ∑ x, u x*v (x-d) := by
    simpa only [add_sub_cancel_right] using shift_sum d (fun x => u x*v (x-d))
  have hboth : (∑ x, u (x+d)*v (x+d)) = ∑ x, u x*v x :=
    shift_sum d (fun x => u x*v x)
  unfold edgePair pairLoad
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hshift, hboth]
  rw [show (∑ x, u x*(2*v x)) = 2*∑ x, u x*v x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
  ring

theorem full_load_form (a b : G) (u v : G → ℝ) :
    (∑ x, u x*fullLoad a b v x) =
      4*edgePair a u v+4*edgePair b u v+edgePair (a+b) u v+edgePair (a-b) u v := by
  unfold fullLoad
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [show ∀ x z : ℝ, x*(4*z) = 4*(x*z) by intros; ring, ← Finset.mul_sum, pair_load_form]

private theorem edge_nonneg (d : G) (u : G → ℝ) : 0 ≤ edgePair d u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem edge_upper (d : G) (u : G → ℝ) :
    edgePair d u u ≤ 4*(∑ x, (u x)^2) := by
  calc
    _ ≤ ∑ x, (2*(u x)^2+2*(u (x+d))^2) := by
      unfold edgePair
      apply Finset.sum_le_sum
      intro x _
      nlinarith only [sq_nonneg (u x+u (x+d))]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [shift_sum d (fun x => (u x)^2)]
      ring

/-- Two-sided compression of the original C19 spring. The middle
stencil still contains all bonds, including bonds into zero-extended
sites on the other side of the mask. -/
def operator (h : ℝ) (a b : G) (mask : G → ℝ) : Grid G →ₗ[ℝ] Grid G where
  toFun u := WithLp.toLp 2 (fun x => h^2*2*mask x*fullLoad a b (fun y => mask y*u y) x)
  map_add' u v := by
    apply PiLp.ext
    intro x
    change h^2*2*mask x*fullLoad a b (fun y => mask y*(u y+v y)) x =
      h^2*2*mask x*fullLoad a b (fun y => mask y*u y) x+
      h^2*2*mask x*fullLoad a b (fun y => mask y*v y) x
    unfold fullLoad pairLoad
    ring
  map_smul' k u := by
    apply PiLp.ext
    intro x
    change h^2*2*mask x*fullLoad a b (fun y => mask y*(k*u y)) x =
      k*(h^2*2*mask x*fullLoad a b (fun y => mask y*u y) x)
    unfold fullLoad pairLoad
    ring

omit [Fintype G] in
@[simp] theorem operator_apply (h : ℝ) (a b : G) (mask : G → ℝ) (u : Grid G) (x : G) :
    operator h a b mask u x = h^2*2*mask x*fullLoad a b (fun y => mask y*u y) x := rfl

theorem operator_form (h : ℝ) (a b : G) (mask : G → ℝ) (u v : Grid G) :
    let p := fun x => mask x*u x
    let q := fun x => mask x*v x
    ⟪u,operator h a b mask v⟫ =
      (2*h^2)*(4*edgePair a p q+4*edgePair b p q+edgePair (a+b) p q+edgePair (a-b) p q) := by
  dsimp only
  rw [← full_load_form]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, operator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem operator_symmetric (h : ℝ) (a b : G) (mask : G → ℝ) :
    Centered.symmetric (operator h a b mask) := by
  intro u v
  simp only [operator_form]
  have he (d : G) (f g : G → ℝ) : edgePair d f g = edgePair d g f := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he a, he b, he (a+b), he (a-b)]

theorem operator_nonnegative (h : ℝ) (a b : G) (mask : G → ℝ) (u : Grid G) :
    0 ≤ ⟪u,operator h a b mask u⟫ := by
  rw [operator_form]
  have e₁ := edge_nonneg a (fun x => mask x*u x)
  have e₂ := edge_nonneg b (fun x => mask x*u x)
  have e₃ := edge_nonneg (a+b) (fun x => mask x*u x)
  have e₄ := edge_nonneg (a-b) (fun x => mask x*u x)
  positivity

theorem operator_upper (h : ℝ) (a b : G) (mask : G → ℝ) (u : Grid G)
    (hm : ∀ x, mask x = 0 ∨ mask x = 1) :
    ⟪u,operator h a b mask u⟫ ≤ 80*h^2*‖u‖^2 := by
  let p := fun x => mask x*u x
  have hp : (∑ x, (p x)^2) ≤ ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro x _
    rcases hm x with hx|hx
    · simpa [p,hx] using (sq_nonneg (u x))
    · simp [p,hx]
  have he (d : G) : edgePair d p p ≤ 4*‖u‖^2 :=
    (edge_upper d p).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  rw [operator_form]
  change (2*h^2)*(4*edgePair a p p+4*edgePair b p p+
    edgePair (a+b) p p+edgePair (a-b) p p) ≤ _
  calc
    _ ≤ (2*h^2)*(40*‖u‖^2) := mul_le_mul_of_nonneg_left
      (by linarith only [he a, he b, he (a+b), he (a-b)]) (by positivity)
    _ = _ := by ring

theorem depth_form_control (h : ℝ) (a b : G) (mask : G → ℝ) (u : Grid G) :
    8*h^2 * edgePair b (fun x => mask x*u x) (fun x => mask x*u x) ≤
      ⟪u,operator h a b mask u⟫ := by
  rw [operator_form]
  have e₁ := edge_nonneg a (fun x => mask x*u x)
  have e₃ := edge_nonneg (a+b) (fun x => mask x*u x)
  have e₄ := edge_nonneg (a-b) (fun x => mask x*u x)
  rw [show 8*h^2 = (2*h^2)*4 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e₁,e₃,e₄]) (by positivity)

/-- The forced depth strain accumulates the native source once in time. -/
theorem forced_depth_bound (a b : G) (mask : G → ℝ)
    (hm : ∀ x, mask x = 0 ∨ mask x = 1) (u f : ℕ → Grid G) (n : ℕ)
    (h₀ : u 0 = 0) (h₁ : u 1 = 0)
    (hsupp : ∀ x, mask x*(u (n+1) x) = u (n+1) x)
    (hstep : ∀ j, (u (j+2)-u (j+1))-(u (j+1)-u j) =
      LayeredWall.h^2 • f j - operator LayeredWall.h a b mask (u (j+1))) :
    edgePair b (u (n+1)) (u (n+1)) ≤ LayeredWall.h^2*(∑ j ∈ Finset.range n, ‖f j‖)^2 := by
  have hcfl (x : Grid G) : ⟪x,operator LayeredWall.h a b mask x⟫ ≤ ‖x‖^2 := by
    refine (operator_upper LayeredWall.h a b mask x hm).trans ?_
    have hh : 80*LayeredWall.h^2 ≤ 1 := by norm_num [LayeredWall.h]
    simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖)
  have he := Centered.forced_spring_energy (operator LayeredWall.h a b mask)
    (operator_symmetric _ _ _ _) (operator_nonnegative _ _ _ _) hcfl u
    (fun j => LayeredWall.h^2 • f j) h₀ h₁ hstep n
  have hd := depth_form_control LayeredWall.h a b mask (u (n+1))
  simp only [hsupp] at hd
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg LayeredWall.h),
    ← Finset.mul_sum] at he
  have hh : 0 < 8*LayeredWall.h^2 := by norm_num [LayeredWall.h]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ _ := hd.trans he
    _ = _ := by ring

omit [Fintype G] in
private theorem path_telescopes (u : G → ℝ) (x d : G) (D : ℕ) :
    (∑ j ∈ Finset.range D, (u (x+(j+1) • d)-u (x+j • d))) = u (x+D • d)-u x := by
  induction D with
  | zero => simp
  | succ D ih => rw [Finset.sum_range_succ, ih]; ring

/-- Paths start in the zero extension. Distinct footprint columns
and distinct depth steps spend distinct bonds in the energy. -/
theorem path_trace_sq {I : Type*} (S : Finset I) (start : I → G)
    (D : ℕ) (d : G) (u : G → ℝ) (hz : ∀ i ∈ S, u (start i) = 0)
    (hinj : Set.InjOn (fun j : I × ℕ => start j.1+j.2 • d)
      ↑(S.product (Finset.range D))) :
    (∑ i ∈ S, |u (start i+D • d)|)^2 ≤ ((S.card : ℝ)*(D : ℝ))*edgePair d u u := by
  classical
  let T := S ×ˢ Finset.range D
  let place := fun j : I × ℕ => start j.1+j.2 • d
  let diff := fun x : G => u (x+d)-u x
  have hpath (i : I) (hi : i ∈ S) :
      |u (start i+D • d)| ≤ ∑ j ∈ Finset.range D, |diff (place (i,j))| := by
    have htel := path_telescopes u (start i) d D
    rw [hz i hi, sub_zero] at htel
    rw [← htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    simp only [diff, place, add_nsmul, one_nsmul, add_assoc]
    exact le_rfl
  have hsum : (∑ i ∈ S, |u (start i+D • d)|) ≤ ∑ j ∈ T, |diff (place j)| := by
    unfold T
    rw [Finset.sum_product]
    exact Finset.sum_le_sum hpath
  have henergy : (∑ j ∈ T, |diff (place j)|^2) ≤ edgePair d u u := by
    have himage : (∑ j ∈ T, |diff (place j)|^2) = ∑ y ∈ T.image place, |diff y|^2 := by
      symm
      apply Finset.sum_image
      intro x hx y hy heq
      exact hinj hx hy heq
    rw [himage]
    calc
      _ ≤ ∑ y : G, |diff y|^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        unfold edgePair
        apply Finset.sum_congr rfl
        intro y _
        rw [sq_abs]
        unfold diff
        ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun j => |diff (place j)|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : (T.card : ℝ) = (S.card : ℝ)*(D : ℝ) := by
    simp [T]
  calc
    _ ≤ (∑ j ∈ T, |diff (place j)|)^2 := by
      apply pow_le_pow_left₀ _ hsum
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := hcs.trans (by rw [← hcard]; exact mul_le_mul_of_nonneg_left henergy (by positivity))

end Sheet

def width (s : FixedScaleWall.Factor) : ℕ := 224*(s : ℕ)
def depth (s : FixedScaleWall.Factor) : ℕ := 390*(s : ℕ)

instance width_nonzero (s : FixedScaleWall.Factor) : NeZero (width s) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) s.pos)⟩

instance depth_nonzero (s : FixedScaleWall.Factor) : NeZero (depth s) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) s.pos)⟩

abbrev Tile (s : FixedScaleWall.Factor) := ZMod (width s) × ZMod (depth s)

def tilePoint (s : FixedScaleWall.Factor) (x : Point) : Tile s := (x.1, x.2)

def tileMask (s : FixedScaleWall.Factor) (cut : ℤ) (x : Tile s) : ℝ :=
  if cut*(s : ℤ) ≤ (x.2.val : ℤ) then 1 else 0

theorem tile_mask_binary (s : FixedScaleWall.Factor) (cut : ℤ) (x : Tile s) :
    tileMask s cut x = 0 ∨ tileMask s cut x = 1 := by
  unfold tileMask
  split <;> simp

theorem tile_mask_lifts (s : FixedScaleWall.Factor) (cut : ℤ) (x : Point) :
    (tileMask s cut (tilePoint s x) : ℂ) = depthMask s cut x := by
  simp only [tileMask, tilePoint, ZMod.val_intCast, depthMask, FixedScaleWall.wrap]
  have hd : (depth s : ℤ) = 390*(s : ℤ) := by simp [depth]
  rw [hd]
  split <;> rename_i h <;> simp [h]

def tileOperator (s : FixedScaleWall.Factor) (cut : ℤ) : Grid (Tile s) →ₗ[ℝ] Grid (Tile s) :=
  operator LayeredWall.h (1,0) (0,1) (tileMask s cut)

def maskedForce (s : FixedScaleWall.Factor) (cut : ℤ) (f : Tile s → ℝ) : Grid (Tile s) :=
  WithLp.toLp 2 (fun x => tileMask s cut x*f x)

def scalarFlight (s : FixedScaleWall.Factor) (cut : ℤ) (f : ℕ → Tile s → ℝ) :
    ℕ → Grid (Tile s)
  | 0 => 0
  | 1 => 0
  | n+2 => (2:ℝ) • scalarFlight s cut f (n+1)-scalarFlight s cut f n+
    LayeredWall.h^2 • maskedForce s cut (f n)-tileOperator s cut (scalarFlight s cut f (n+1))

theorem scalar_flight_supported (s : FixedScaleWall.Factor) (cut : ℤ) (f : ℕ → Tile s → ℝ) :
    ∀ n x, tileMask s cut x*scalarFlight s cut f n x = scalarFlight s cut f n x := by
  intro n x
  rcases tile_mask_binary s cut x with hx|hx
  · have h (j : ℕ) : scalarFlight s cut f j x = 0 ∧ scalarFlight s cut f (j+1) x = 0 := by
      induction j with
      | zero => simp [scalarFlight]
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        change 2*scalarFlight s cut f (j+1) x-scalarFlight s cut f j x+
          LayeredWall.h^2*(tileMask s cut x*f j x)-
          (LayeredWall.h^2*2*tileMask s cut x*
            fullLoad (1,0) (0,1) (fun y => tileMask s cut y*scalarFlight s cut f (j+1) y) x) = 0
        simp [hx, ih.1, ih.2]
    rw [hx, (h n).1, zero_mul]
  · rw [hx, one_mul]

def tileSource (s : FixedScaleWall.Factor) (cut : ℤ) (f : ℕ → Tile s → ℂ) : Source :=
  fun n x => depthMask s cut x*f n (tilePoint s x)

def joinedFlight (s : FixedScaleWall.Factor) (cut : ℤ) (f : ℕ → Tile s → ℂ)
    (n : ℕ) (x : Tile s) : ℂ :=
  scalarFlight s cut (fun j z => (f j z).re) n x+
    (scalarFlight s cut (fun j z => (f j z).im) n x : ℂ)*Complex.I

private theorem full_load_joined (s : FixedScaleWall.Factor) (cut : ℤ)
    (f : ℕ → Tile s → ℂ) (n : ℕ) (x : Tile s) :
    fullLoad (1,0) (0,1) (joinedFlight s cut f n) x =
      (fullLoad (1,0) (0,1) (scalarFlight s cut (fun j z => (f j z).re) n) x : ℝ) +
      ((fullLoad (1,0) (0,1) (scalarFlight s cut (fun j z => (f j z).im) n) x : ℝ) : ℂ)*
        Complex.I := by
  unfold fullLoad pairLoad joinedFlight
  push_cast
  ring

/-- The compressed periodic-sheet recurrence gives the exact original
infinite-coordinate detector response to any periodic exterior drive. -/
theorem tile_response_is_native (s : FixedScaleWall.Factor) (cut : ℤ) (f : ℕ → Tile s → ℂ)
    (n : ℕ) (x : Point) :
    response (depthMask s cut) (tileSource s cut f) n x =
      joinedFlight s cut f (n+1) (tilePoint s x) := by
  let g : ℕ → Layer := fun j z => joinedFlight s cut f j (tilePoint s z)
  let u : ℕ → Phase := fun j => (g j,g (j+1))
  have hzero : u 0 = 0 := by
    apply Prod.ext
    · funext z
      simp [u, g, joinedFlight, scalarFlight]
    · funext z
      simp [u, g, joinedFlight, scalarFlight]
  have hstep (j : ℕ) : u (j+1) =
      shift (depthMask s cut) (u j)+kick (tileSource s cut f j) := by
    apply Prod.ext
    · simp [u, kick]
    · funext z
      change g (j+2) z = 2*g (j+1) z -
        (LayeredWall.h : ℂ)^2*2*(depthMask s cut z*bondLoad (g (j+1)) z) - g j z +
          (LayeredWall.h : ℂ)^2 * tileSource s cut f j z
      change joinedFlight s cut f (j+2) (tilePoint s z) = _
      have hl : bondLoad (g (j+1)) z =
          fullLoad (1,0) (0,1) (joinedFlight s cut f (j+1)) (tilePoint s z) :=
        periodic_load_is_native (width s) (depth s) (joinedFlight s cut f (j+1)) z
      have hc := Complex.re_add_im (f j (tilePoint s z))
      rw [hl, full_load_joined, tileSource, ← tile_mask_lifts, ← hc]
      simp only [g, joinedFlight, scalarFlight, tileOperator, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, operator_apply, maskedForce,
        scalar_flight_supported]
      push_cast
      ring
  have h := causalSum_of_step (shift (depthMask s cut)) u
    (fun j => kick (tileSource s cut f j)) hzero hstep n
  exact congrFun (congrArg Prod.snd h).symm x

def offsets (s : FixedScaleWall.Factor) : Finset ℤ :=
  Finset.Icc (-((s : ℤ)/2)) ((s : ℤ)/2)

def sourceFace (s : FixedScaleWall.Factor) (y i : ℤ) : Tile s :=
  tilePoint s (y*(s : ℤ)+i, 71*(s : ℤ)-1)

def depthSteps (s : FixedScaleWall.Factor) : ℕ := 99*(s : ℕ)+1

theorem path_point (s : FixedScaleWall.Factor) (y i : ℤ) (j : ℕ) :
    sourceFace s y i+j • ((0,1) : Tile s) =
      tilePoint s (y*(s : ℤ)+i, 71*(s : ℤ)-1+(j : ℤ)) := by
  apply Prod.ext
  · simp [sourceFace, tilePoint]
  · simp [sourceFace, tilePoint, nsmul_eq_mul]

theorem path_reaches_detector (s : FixedScaleWall.Factor) (y i : ℤ) :
    sourceFace s y i+depthSteps s • ((0,1) : Tile s) =
      tilePoint s (y*(s : ℤ)+i, 170*(s : ℤ)) := by
  rw [path_point]
  have hs : (depthSteps s : ℤ) = 99*(s : ℤ)+1 := by simp [depthSteps]
  rw [hs, show 71*(s : ℤ)-1+(99*(s : ℤ)+1) = 170*(s : ℤ) by ring]

private theorem int_cast_inj_small (N : ℕ) (x y : ℤ)
    (hxy : (x : ZMod N) = (y : ZMod N))
    (ha : x-y < (N : ℤ)) (hb : y-x < (N : ℤ)) : x = y := by
  have hz : ((x-y : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, hxy, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  by_cases h : y ≤ x
  · have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h) ha hd
    exact sub_eq_zero.mp he
  · have he : (N : ℤ) ∣ y-x := by
      simpa only [neg_sub] using (Int.dvd_neg.mpr hd)
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hb he)).symm

theorem depth_paths_disjoint (s : FixedScaleWall.Factor) (y : ℤ) :
    Set.InjOn (fun q : ℤ × ℕ => sourceFace s y q.1+q.2 • ((0,1) : Tile s))
      ↑((offsets s).product (Finset.range (depthSteps s))) := by
  intro i hi j hj h
  have hii := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
  have hji := Finset.mem_Icc.mp (Finset.mem_product.mp hj).1
  have hid := Finset.mem_range.mp (Finset.mem_product.mp hi).2
  have hjd := Finset.mem_range.mp (Finset.mem_product.mp hj).2
  change sourceFace s y i.1+i.2 • ((0,1) : Tile s) =
    sourceFace s y j.1+j.2 • ((0,1) : Tile s) at h
  rw [path_point, path_point] at h
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hwidth : (width s : ℤ) = 224*(s : ℤ) := by simp [width]
  have hdepth : (depth s : ℤ) = 390*(s : ℤ) := by simp [depth]
  have hsteps : (depthSteps s : ℤ) = 99*(s : ℤ)+1 := by simp [depthSteps]
  have hid' : (i.2 : ℤ) < (depthSteps s : ℤ) := by exact_mod_cast hid
  have hjd' : (j.2 : ℤ) < (depthSteps s : ℤ) := by exact_mod_cast hjd
  apply Prod.ext
  · have hf := int_cast_inj_small (width s) _ _ (congrArg Prod.fst h)
      (by rw [hwidth]; omega) (by rw [hwidth]; omega)
    omega
  · have hf := int_cast_inj_small (depth s) _ _ (congrArg Prod.snd h)
      (by rw [hdepth]; omega) (by rw [hdepth]; omega)
    omega

private theorem path_starts_at_zero (s : FixedScaleWall.Factor) (y i : ℤ) :
    tileMask s 71 (sourceFace s y i) = 0 := by
  have h : ¬ 71*(s : ℤ) ≤ (FixedScaleWall.wrap s (y*(s : ℤ)+i,71*(s : ℤ)-1)).2 := by
    have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
    change ¬ 71*(s : ℤ) ≤ (71*(s : ℤ)-1) % (390*(s : ℤ))
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hz := tile_mask_lifts s 71 (y*(s : ℤ)+i,71*(s : ℤ)-1)
  rw [depthMask, ite_eq_right h] at hz
  exact_mod_cast hz

private theorem offsets_card (s : FixedScaleWall.Factor) : ((offsets s).card : ℝ) ≤ 2*(s : ℝ) := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hh : ((offsets s).card : ℤ) ≤ 2*(s : ℤ) := by
    have hle : -((s : ℤ)/2) ≤ (s : ℤ)/2+1 := by omega
    have hcard : ((offsets s).card : ℤ) = (s : ℤ)/2+1-(-((s : ℤ)/2)) :=
      Int.card_Icc_of_le _ _ hle
    rw [hcard]
    omega
  exact_mod_cast hh

private theorem masked_force_norm (s : FixedScaleWall.Factor) (cut : ℤ) (f : Tile s → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hf : ∀ x, |f x| ≤ R) :
    ‖maskedForce s cut f‖ ≤ 300*(s : ℝ)*R := by
  have hsq : ‖maskedForce s cut f‖^2 ≤ (300*(s : ℝ)*R)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Tile s, R^2 := by
        apply Finset.sum_le_sum
        intro x _
        change (tileMask s cut x*f x)^2 ≤ R^2
        rcases tile_mask_binary s cut x with hx|hx
        · simpa [hx] using (sq_nonneg R)
        · rw [hx, one_mul, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      _ = (224*390)*(s : ℝ)^2*R^2 := by
        have hcard : Fintype.card (Tile s) = width s*depth s := by
          change Fintype.card (ZMod (width s) × ZMod (depth s)) = _
          rw [Fintype.card_prod, ZMod.card, ZMod.card]
        rw [Finset.sum_const, Finset.card_univ, hcard]
        simp only [nsmul_eq_mul, Nat.cast_mul, width, depth]
        ring
      _ ≤ _ := by
        have hnon : 0 ≤ (s : ℝ)^2*R^2 := by positivity
        nlinarith only [hnon]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem scalar_screen_trace_accumulated (s : FixedScaleWall.Factor) (y : ℤ)
    (f : ℕ → Tile s → ℝ) (n : ℕ) :
    (∑ i ∈ offsets s, |scalarFlight s 71 f (n+1)
      (tilePoint s (y*(s : ℤ)+i, 170*(s : ℤ)))|) ≤
      20*(s : ℝ)*LayeredWall.h*(∑ j ∈ Finset.range n, ‖maskedForce s 71 (f j)‖) := by
  let u := scalarFlight s 71 f
  have hp (j : ℕ) : (u (j+2)-u (j+1))-(u (j+1)-u j) =
      LayeredWall.h^2 • maskedForce s 71 (f j)-tileOperator s 71 (u (j+1)) := by
    conv_lhs => rw [show u (j+2) = (2:ℝ) • u (j+1)-u j+
      LayeredWall.h^2 • maskedForce s 71 (f j)-tileOperator s 71 (u (j+1)) by rfl, two_smul]
    abel
  have hE := forced_depth_bound (1,0) (0,1) (tileMask s 71) (tile_mask_binary s 71) u
    (fun j => maskedForce s 71 (f j)) n rfl rfl (scalar_flight_supported s 71 f (n+1)) hp
  have hs (i : ℤ) (_ : i ∈ offsets s) : u (n+1) (sourceFace s y i) = 0 := by
    have ha := scalar_flight_supported s 71 f (n+1) (sourceFace s y i)
    rw [path_starts_at_zero, zero_mul] at ha
    exact ha.symm
  have htrace := path_trace_sq (offsets s) (sourceFace s y) (depthSteps s) (0,1)
    (u (n+1)) hs (depth_paths_disjoint s y)
  simp_rw [path_reaches_detector] at htrace
  have hD : (depthSteps s : ℝ) ≤ 100*(s : ℝ) := by
    have hp₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ (s : ℕ) from s.pos)
    have hh : (depthSteps s : ℝ) = 99*(s : ℝ)+1 := by simp [depthSteps]
    linarith only [hp₁, hh]
  have hmul : ((offsets s).card : ℝ)*(depthSteps s : ℝ) ≤ (20*(s : ℝ))^2 := by
    have hh := mul_le_mul (offsets_card s) hD (by positivity) (by positivity)
    nlinarith only [hh, sq_nonneg (s : ℝ)]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by
    have : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
    positivity)).mp
  refine htrace.trans ?_
  calc
    _ ≤ (20*(s : ℝ))^2*(LayeredWall.h^2*(∑ j ∈ Finset.range n, ‖maskedForce s 71 (f j)‖)^2) :=
      mul_le_mul hmul hE (edge_nonneg _ _) (sq_nonneg _)
    _ = _ := by ring

theorem scalar_screen_trace (s : FixedScaleWall.Factor) (y : ℤ) (f : ℕ → Tile s → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hf : ∀ n x, |f n x| ≤ R) (n : ℕ) :
    (∑ i ∈ offsets s, |scalarFlight s 71 f (n+1)
      (tilePoint s (y*(s : ℤ)+i, 170*(s : ℤ)))|) ≤
      6000*(s : ℝ)^2*(n : ℝ)*LayeredWall.h*R := by
  have hsum : (∑ j ∈ Finset.range n, ‖maskedForce s 71 (f j)‖) ≤ (n : ℝ)*(300*(s : ℝ)*R) := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (fun j _ => masked_force_norm s 71 (f j) R hR (hf j))
    simpa using hh
  have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  calc
    _ ≤ _ := (scalar_screen_trace_accumulated s y f n).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

theorem detector_weight_le (s : FixedScaleWall.Factor) (y : ℤ) (e : ℕ × Point) :
    ‖detectorWeight s y e‖ ≤ LayeredWall.h/(s : ℝ)^2 := by
  have hphase : ‖phasor (FixedScaleWall.waveAngle s*(e.1 : ℝ))‖ = 1 := by
    have h := normSq_phasor (FixedScaleWall.waveAngle s*(e.1 : ℝ))
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (phasor (FixedScaleWall.waveAngle s*(e.1 : ℝ)))]
  have hw (q : ℝ) : (max (1-q^2) 0)^2 ≤ 1 := by
    have hh : max (1-q^2) 0 ≤ 1 := max_le (by linarith [sq_nonneg q]) (by norm_num)
    simpa only [one_pow] using pow_le_pow_left₀ (le_max_right _ _) hh 2
  have hh : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  unfold detectorWeight
  dsimp only
  rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (LayeredWall.h/(s : ℝ)^2*1)*(1/2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw _) (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith [div_nonneg hh (sq_nonneg (s:ℝ))]
  · rw [abs_of_nonneg (by positivity), mul_one]
    exact mul_le_of_le_one_right (by positivity) (hw _)

theorem detector_weight_mass_le (s : FixedScaleWall.Factor) (y : ℤ) :
    (∑ e ∈ detectorEvents s y, ‖detectorWeight s y e‖) ≤ 14032*LayeredWall.h := by
  have hs : (0:ℝ) < s := by exact_mod_cast s.pos
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast s.pos
  have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  have hsites : ((detectorSites s y).card : ℝ) ≤ 2*(s : ℝ) := by
    exact (show ((detectorSites s y).card : ℝ) ≤ (offsets s).card by
      exact_mod_cast Finset.card_image_le).trans (offsets_card s)
  have hsteps : ((7015*(s : ℕ)+1 : ℕ) : ℝ) ≤ 7016*(s : ℝ) := by
    push_cast
    linarith
  calc
    _ ≤ ∑ _ ∈ detectorEvents s y, LayeredWall.h/(s : ℝ)^2 :=
      Finset.sum_le_sum (fun e _ => detector_weight_le s y e)
    _ = ((7015*(s : ℕ)+1 : ℕ) : ℝ)*(detectorSites s y).card*
        (LayeredWall.h/(s : ℝ)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul, detectorEvents]
      change (((Finset.range (7015*(s : ℕ)+1)) ×ˢ (detectorSites s y)).card : ℝ)*
        (LayeredWall.h/(s : ℝ)^2) = _
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
    _ ≤ (7016*(s : ℝ))*(2*(s : ℝ))*(LayeredWall.h/(s : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsteps hsites (by positivity) (by positivity))
        (by positivity)
    _ = _ := by field_simp; ring

private theorem joined_norm (s : FixedScaleWall.Factor) (cut : ℤ)
    (f : ℕ → Tile s → ℂ) (n : ℕ) (x : Tile s) :
    ‖joinedFlight s cut f n x‖ ≤ |scalarFlight s cut (fun j z => (f j z).re) n x|+
      |scalarFlight s cut (fun j z => (f j z).im) n x| := by
  unfold joinedFlight
  apply (norm_add_le _ _).trans
  simp [Complex.norm_real, Real.norm_eq_abs]

theorem screen_line_bound (s : FixedScaleWall.Factor) (y : ℤ) (f : ℕ → Tile s → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hf : ∀ n x, ‖f n x‖ ≤ R) (n : ℕ) :
    (∑ x ∈ detectorSites s y, ‖response (depthMask s 71) (tileSource s 71 f) n x‖) ≤
      12000*(s : ℝ)^2*(n : ℝ)*LayeredWall.h*R := by
  classical
  have hi : Set.InjOn (fun i : ℤ => (y*(s : ℤ)+i,170*(s : ℤ))) ↑(offsets s) := by
    intro a _ b _ h
    exact add_left_cancel (congrArg Prod.fst h)
  change (∑ x ∈ (offsets s).image _, _) ≤ _
  rw [Finset.sum_image (fun a ha b hb h => hi ha hb h)]
  simp_rw [tile_response_is_native]
  have h₁ := scalar_screen_trace s y (fun j z => (f j z).re) R hR
    (fun j z => (Complex.abs_re_le_norm _).trans (hf j z)) n
  have h₂ := scalar_screen_trace s y (fun j z => (f j z).im) R hR
    (fun j z => (Complex.abs_im_le_norm _).trans (hf j z)) n
  refine (Finset.sum_le_sum (fun i _ => joined_norm s 71 f (n+1) _)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [h₁,h₂]

/-- Unnormalized spatial Euclidean norm on the exact periodic sheet. -/
def tileL2 (s : FixedScaleWall.Factor) (f : Tile s → ℂ) : ℝ :=
  Real.sqrt (∑ x, ‖f x‖^2)

theorem tileL2_nonneg (s : FixedScaleWall.Factor) (f : Tile s → ℂ) :
    0 ≤ tileL2 s f := Real.sqrt_nonneg _

theorem tileL2_sq (s : FixedScaleWall.Factor) (f : Tile s → ℂ) :
    (tileL2 s f)^2 = ∑ x, ‖f x‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem tileL2_mul_le (s : FixedScaleWall.Factor) (a b : Tile s → ℂ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, ‖a x‖ ≤ A) :
    tileL2 s (fun x => a x*b x) ≤ A*tileL2 s b := by
  apply (sq_le_sq₀ (tileL2_nonneg _ _) (mul_nonneg hA (tileL2_nonneg _ _))).mp
  rw [tileL2_sq, mul_pow, tileL2_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha x) _) (sq_nonneg _)

private theorem masked_norm_le_tileL2 (s : FixedScaleWall.Factor) (f : Tile s → ℂ)
    (w : Tile s → ℝ) (hw : ∀ x, |w x| ≤ ‖f x‖) : ‖maskedForce s 71 w‖ ≤ tileL2 s f := by
  apply (sq_le_sq₀ (norm_nonneg _) (tileL2_nonneg _ _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, tileL2_sq]
  apply Finset.sum_le_sum
  intro x _
  change (tileMask s 71 x*w x)^2 ≤ ‖f x‖^2
  rcases tile_mask_binary s 71 x with hz | ho
  · simpa only [hz, zero_mul, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ‖f x‖
  · rw [ho, one_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw x) _

theorem screen_line_l2_bound (s : FixedScaleWall.Factor) (y : ℤ)
    (f : ℕ → Tile s → ℂ) (n : ℕ) :
    (∑ x ∈ detectorSites s y, ‖response (depthMask s 71) (tileSource s 71 f) n x‖) ≤
      40*(s : ℝ)*LayeredWall.h*(∑ j ∈ Finset.range n, tileL2 s (f j)) := by
  classical
  have hi : Set.InjOn (fun i : ℤ => (y*(s : ℤ)+i,170*(s : ℤ))) ↑(offsets s) := by
    intro a _ b _ h
    exact add_left_cancel (congrArg Prod.fst h)
  change (∑ x ∈ (offsets s).image _, _) ≤ _
  rw [Finset.sum_image (fun a ha b hb h => hi ha hb h)]
  simp_rw [tile_response_is_native]
  have h₁ := scalar_screen_trace_accumulated s y (fun j z => (f j z).re) n
  have h₂ := scalar_screen_trace_accumulated s y (fun j z => (f j z).im) n
  have hr : (∑ j ∈ Finset.range n, ‖maskedForce s 71 (fun z => (f j z).re)‖) ≤
      ∑ j ∈ Finset.range n, tileL2 s (f j) :=
    Finset.sum_le_sum fun j _ => masked_norm_le_tileL2 s (f j) _ (fun x => Complex.abs_re_le_norm _)
  have hm : (∑ j ∈ Finset.range n, ‖maskedForce s 71 (fun z => (f j z).im)‖) ≤
      ∑ j ∈ Finset.range n, tileL2 s (f j) :=
    Finset.sum_le_sum fun j _ => masked_norm_le_tileL2 s (f j) _ (fun x => Complex.abs_im_le_norm _)
  have ht : 0 ≤ 20*(s : ℝ)*LayeredWall.h := by norm_num [LayeredWall.h]
  have h₃ := mul_le_mul_of_nonneg_left hr ht
  have h₄ := mul_le_mul_of_nonneg_left hm ht
  refine (Finset.sum_le_sum (fun i _ => joined_norm s 71 f (n+1) _)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄]

def receiverWorkConstant : ℝ := 40*7016*LayeredWall.h^2

/-- Only the cumulative spatial norm through the receiver horizon
enters this bound. Isolated large samples need not obey a uniform
pointwise cap. -/
theorem raw_drive_accumulated_l2 (s : FixedScaleWall.Factor) (y : ℤ)
    (f : ℕ → Tile s → ℂ) :
    ‖driveRecord s y (depthMask s 71) (tileSource s 71 f)‖ ≤
      receiverWorkConstant*(∑ j ∈ Finset.range (7015*(s : ℕ)), tileL2 s (f j)) := by
  let N : ℕ := 7015*(s : ℕ)
  let S : ℝ := ∑ j ∈ Finset.range N, tileL2 s (f j)
  let K : ℝ := LayeredWall.h/(s : ℝ)^2*(40*(s : ℝ)*LayeredWall.h*S)
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => tileL2_nonneg _ _
  have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  have hnorm (n : ℕ) (hn : n ∈ Finset.range (N+1)) :
      ‖∑ x ∈ detectorSites s y, detectorWeight s y (n,x)*
        response (depthMask s 71) (tileSource s 71 f) n x‖ ≤ K := by
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsum : (∑ j ∈ Finset.range n, tileL2 s (f j)) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
        (fun j _ _ => tileL2_nonneg _ _)
    refine (norm_sum_le _ _).trans ?_
    unfold K
    calc
      _ ≤ ∑ x ∈ detectorSites s y, LayeredWall.h/(s : ℝ)^2*
          ‖response (depthMask s 71) (tileSource s 71 f) n x‖ := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (detector_weight_le s y (n,x)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((screen_line_l2_bound s y f n).trans
          (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity)
  have hN : (N : ℝ) = 7015*(s : ℝ) := by simp [N]
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ (s : ℕ) from s.pos)
  unfold driveRecord referenceRecord detectorEvents
  change ‖∑ e ∈ Finset.range (N+1) ×ˢ detectorSites s y,
    detectorWeight s y e*response (depthMask s 71) (tileSource s 71 f) e.1 e.2‖ ≤ _
  rw [Finset.sum_product]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1), K := Finset.sum_le_sum hnorm
    _ = ((N : ℝ)+1)*K := by simp
    _ ≤ (7016*(s : ℝ))*K := by
      apply mul_le_mul_of_nonneg_right _ (by unfold K; positivity)
      linarith only [hN, hs₁]
    _ = _ := by
      unfold K receiverWorkConstant
      field_simp
      rfl

def screenStabilityConstant : ℝ := 12000*7016*7015*LayeredWall.h^2

/-- A uniform bound in measured source units controls the original raw
receiver. The constant has no dependence on the lattice pitch. -/
theorem raw_drive_stability (s : FixedScaleWall.Factor) (y : ℤ) (f : ℕ → Tile s → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hf : ∀ n x, ‖f n x‖ ≤ δ/(s : ℝ)^2) :
    ‖driveRecord s y (depthMask s 71) (tileSource s 71 f)‖ ≤ screenStabilityConstant*δ := by
  unfold driveRecord referenceRecord detectorEvents
  change ‖∑ e ∈ Finset.range (7015*(s : ℕ)+1) ×ˢ detectorSites s y,
    detectorWeight s y e*response (depthMask s 71) (tileSource s 71 f) e.1 e.2‖ ≤ _
  rw [Finset.sum_product]
  refine (norm_sum_le _ _).trans ?_
  let N : ℕ := 7015*(s : ℕ)
  let K : ℝ := LayeredWall.h/(s : ℝ)^2*(12000*(N : ℝ)*LayeredWall.h*δ)
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  have hnorm (n : ℕ) (hn : n ∈ Finset.range (N+1)) :
      ‖∑ x ∈ detectorSites s y, detectorWeight s y (n,x)*
        response (depthMask s 71) (tileSource s 71 f) n x‖ ≤ K := by
    have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    have hh := screen_line_bound s y f (δ/(s : ℝ)^2) (by positivity) hf n
    have hh' : (∑ x ∈ detectorSites s y, ‖response (depthMask s 71) (tileSource s 71 f) n x‖)
        ≤ 12000*(N : ℝ)*LayeredWall.h*δ := by
      refine hh.trans ?_
      rw [show 12000*(s : ℝ)^2*(n : ℝ)*LayeredWall.h*(δ/(s : ℝ)^2) =
        12000*(n : ℝ)*LayeredWall.h*δ by field_simp]
      have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
      gcongr
    refine (norm_sum_le _ _).trans ?_
    unfold K
    calc
      _ ≤ ∑ x ∈ detectorSites s y, LayeredWall.h/(s : ℝ)^2*
          ‖response (depthMask s 71) (tileSource s 71 f) n x‖ := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (detector_weight_le s y (n,x)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
        exact mul_le_mul_of_nonneg_left hh' (by positivity)
  have hN : (N : ℝ) = 7015*(s : ℝ) := by simp [N]
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ (s : ℕ) from s.pos)
  have htime : 0 ≤ LayeredWall.h := by norm_num [LayeredWall.h]
  change (∑ n ∈ Finset.range (N+1), _) ≤ _
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1), K := Finset.sum_le_sum hnorm
    _ = ((N : ℝ)+1)*K := by simp
    _ ≤ (7016*(s : ℝ))*K := by
      apply mul_le_mul_of_nonneg_right _ (by unfold K; positivity)
      linarith only [hN, hs₁]
    _ = _ := by
      unfold K screenStabilityConstant
      rw [hN]
      field_simp

open Filter in
theorem raw_drive_vanishes_of_scaled_bound (s : ℕ → FixedScaleWall.Factor) (y : ℤ)
    (f : ∀ n, ℕ → Tile (s n) → ℂ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n) (hzero : Tendsto δ atTop (nhds 0))
    (hf : ∀ n j x, ‖f n j x‖ ≤ δ n/(s n : ℝ)^2) :
    Tendsto (fun n => driveRecord (s n) y (depthMask (s n) 71) (tileSource (s n) 71 (f n)))
      atTop (nhds 0) := by
  apply squeeze_zero_norm (fun n => raw_drive_stability (s n) y (f n) (δ n) (hδ n) (hf n))
  simpa only [mul_zero] using hzero.const_mul screenStabilityConstant

def tileRepresentative (s : FixedScaleWall.Factor) (x : Tile s) : Point :=
  (x.1.val, x.2.val)

theorem tile_representative_wrap (s : FixedScaleWall.Factor) (x : Point) :
    tileRepresentative s (tilePoint s x) = FixedScaleWall.wrap s x := by
  apply Prod.ext
  · change ((x.1 : ZMod (width s)).val : ℤ) = x.1 % (224*(s : ℤ))
    rw [ZMod.val_intCast]
    congr 1
  · change ((x.2 : ZMod (depth s)).val : ℤ) = x.2 % (390*(s : ℤ))
    rw [ZMod.val_intCast]
    congr 1

/-- A source computed on the periodic live history may be handed directly
to the stability estimate without changing its native coordinates. -/
theorem periodic_source_stability (s : FixedScaleWall.Factor) (y : ℤ) (f : Source)
    (hf : ∀ j x, f j (FixedScaleWall.wrap s x) = f j x)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hfmax : ∀ n x, ‖restricted (depthMask s 71) (f n) x‖ ≤ δ/(s : ℝ)^2) :
    ‖driveRecord s y (depthMask s 71)
      (fun n => restricted (depthMask s 71) (f n))‖ ≤ screenStabilityConstant*δ := by
  let g : ℕ → Tile s → ℂ := fun j z => restricted (depthMask s 71) (f j) (tileRepresentative s z)
  have hmask (x : Point) : depthMask s 71 (FixedScaleWall.wrap s x) = depthMask s 71 x := by
    simp only [depthMask, FixedScaleWall.wrap_idempotent]
  have hsource : tileSource s 71 g = fun n => restricted (depthMask s 71) (f n) := by
    funext j x
    have hid : depthMask s 71 x*depthMask s 71 x = depthMask s 71 x := by
      linear_combination exterior_mask_binary s 71 x
    simp only [tileSource, g, tile_representative_wrap, hf, hmask, restricted, ← mul_assoc, hid]
  rw [← hsource]
  exact raw_drive_stability s y g δ hδ (fun j x => hfmax j (tileRepresentative s x))

theorem bond_wrap (s : FixedScaleWall.Factor) (f : Layer)
    (hf : ∀ x, f (FixedScaleWall.wrap s x) = f x) (x : Point) :
    bondLoad f (FixedScaleWall.wrap s x) = bondLoad f x := by
  have he (a b : ℤ) : f (move (FixedScaleWall.wrap s x) a b) = f (move x a b) := by
    rw [← hf (move (FixedScaleWall.wrap s x) a b), FixedScaleWall.wrap_move, hf]
  simp only [bondLoad, hf, he]

theorem tile_step_wrap (s : FixedScaleWall.Factor) (u v : Point → SlitPlanar.Cell ℂ)
    (hu : ∀ x, u (FixedScaleWall.wrap s x) = u x)
    (hv : ∀ x, v (FixedScaleWall.wrap s x) = v x) (x : Point) :
    LayeredWall.step LayeredWall.h u v (FixedScaleWall.wrap s x) =
      LayeredWall.step LayeredWall.h u v x := by
  have he (f : SlitPlanar.Cell ℂ → ℂ) : ∀ z, (f ∘ v) (FixedScaleWall.wrap s z) = (f ∘ v) z :=
    fun z => congrArg f (hv z)
  simp only [LayeredWall.step, hu, hv, bond_wrap s _ (he SlitPlanar.area),
    bond_wrap s _ (he SlitPlanar.Cell.clock), bond_wrap s _ (he SlitPlanar.Cell.signal)]

theorem native_flight_wrap (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) (n : ℕ) (x : Point) :
    liveLayer s c n (FixedScaleWall.wrap s x) = liveLayer s c n x := by
  have hs (b : Bool) (z : Point) :
      FixedScaleWall.start s c b (FixedScaleWall.wrap s z) = FixedScaleWall.start s c b z := by
    simp only [FixedScaleWall.start, FixedScaleWall.matter_periodic, hc, FixedScaleWall.wrap_idempotent]
  have h (j : ℕ) :
      (∀ z, liveLayer s c j (FixedScaleWall.wrap s z) = liveLayer s c j z) ∧
      (∀ z, liveLayer s c (j+1) (FixedScaleWall.wrap s z) = liveLayer s c (j+1) z) := by
    induction j with
    | zero => exact ⟨hs true, hs false⟩
    | succ j hj => exact ⟨hj.2, tile_step_wrap s _ _ hj.1 hj.2⟩
  exact (h n).1 x

theorem native_bulk_screen_stability (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x)
    (δm δw δa : ℝ) (hm : 0 ≤ δm) (hw : 0 ≤ δw) (ha : 0 ≤ δa)
    (hmatter : ∀ n x, ‖matterSource (depthMask s 71) s c n x‖ ≤ δm/(s : ℝ)^2)
    (hwell : ∀ n x, ‖wellSource (depthMask s 71) s c n x‖ ≤ δw/(s : ℝ)^2)
    (harea : ∀ n x, ‖areaSource (depthMask s 71) s c n x‖ ≤ δa/(s : ℝ)^2) :
    ‖(screenContributions s c y 71).matter‖ ≤ screenStabilityConstant*δm ∧
    ‖(screenContributions s c y 71).restoring‖ ≤ screenStabilityConstant*δw ∧
    ‖(screenContributions s c y 71).area‖ ≤ screenStabilityConstant*δa := by
  have h (n x) := native_flight_wrap s c hc (n+1) x
  have hb (n : ℕ) (x : Point) := bond_wrap s (SlitPlanar.area ∘ liveLayer s c (n+1))
    (fun z => congrArg SlitPlanar.area (h n z)) x
  exact ⟨periodic_source_stability s y _ (fun n x => by simp [matterLoad, h n x]) δm hm hmatter,
    periodic_source_stability s y _ (fun n x => by simp [wellLoad, h n x]) δw hw hwell,
    periodic_source_stability s y _
      (fun n x => by simp only [areaLoad, h n x, hb n x])
      δa ha harea⟩

end
end YoungInterference.ExteriorStability
