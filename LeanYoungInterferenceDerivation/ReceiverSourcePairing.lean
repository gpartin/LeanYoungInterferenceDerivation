/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.IlluminatedFringeBudget

/-! # Retarded source pairing for the fixed live-wall screen -/
namespace YoungInterference.ReceiverSourcePairing

open ExteriorScreen ExteriorStability IlluminatedFringeBudget LayeredMargins SlitSheet Filter
open scoped BigOperators

noncomputable section

theorem prepared_profile_unique (s : FixedScaleWall.Factor) :
    ∃! c : Point → ℝ, (∀ x, 7 ≤ c x ∧ c x ≤ 19) ∧
      (∀ x, c (FixedScaleWall.wrap s x) = c x) ∧ FixedScaleWall.AxiallyBalanced s c := by
  obtain ⟨c, hc⟩ := FixedScaleWall.exists_equilibrium s
  refine ⟨c, hc, ?_⟩
  intro b hb
  have compare (a b : Point → ℝ)
      (ha : (∀ x, 7 ≤ a x ∧ a x ≤ 19) ∧ (∀ x, a (FixedScaleWall.wrap s x) = a x) ∧
        FixedScaleWall.AxiallyBalanced s a)
      (hb : (∀ x, 7 ≤ b x ∧ b x ≤ 19) ∧ (∀ x, b (FixedScaleWall.wrap s x) = b x) ∧
        FixedScaleWall.AxiallyBalanced s b) : ∀ x, a x ≤ b x :=
    LayeredWall.axial_comparison_finite (tilePoint s) (tileRepresentative s) (FixedScaleWall.matter s)
      a b (fun x => by rw [tile_representative_wrap, ha.2.1])
      (fun x => by rw [tile_representative_wrap, hb.2.1]) ha.1 hb.1
      (fun x => (ha.2.2 x).trans_le (hb.2.2 x).ge)
  exact funext fun x => le_antisymm (compare b c hb hc x) (compare c b hc hb x)

def sourceLayers (s : FixedScaleWall.Factor) : Finset ℕ :=
  Finset.range (7015*(s : ℕ))

private def column (s : FixedScaleWall.Factor) (a : Tile s) : Layer :=
  tileSource s 71 (fun _ x => if x = a then 1 else 0) 0

private theorem source_expansion (s : FixedScaleWall.Factor) (f : ℕ → Tile s → ℂ) (j : ℕ) :
    tileSource s 71 f j = ∑ a : Tile s, f j a • column s a := by
  classical
  funext x
  simp [tileSource, column, Finset.sum_apply, mul_comm]

private def kickLinear : Layer →ₗ[ℂ] Phase where
  toFun := kick
  map_add' a b := by simp [kick, smul_add]
  map_smul' r a := by
    simp only [kick, RingHom.id_apply, Prod.smul_mk, smul_zero, smul_comm r]

private def columnResponse (s : FixedScaleWall.Factor) (a : Tile s) (d : ℕ) (x : Point) : ℂ :=
  (((shift (depthMask s 71))^d) (kick (column s a))).2 x

private theorem response_columns (s : FixedScaleWall.Factor) (f : ℕ → Tile s → ℂ)
    (n : ℕ) (x : Point) :
    response (depthMask s 71) (tileSource s 71 f) n x =
      ∑ j ∈ Finset.range n, ∑ a : Tile s, f j a * columnResponse s a (n-(j+1)) x := by
  change (∑ j ∈ Finset.range n, ((shift (depthMask s 71))^(n-(j+1)))
    (kickLinear (tileSource s 71 f j))).2 x = _
  simp only [source_expansion s f, map_sum, map_smul, Prod.snd_sum, Finset.sum_apply]
  rfl

/-- The complex response of the original detector to a unit force at one
periodic cube and one update. There is no free phase or receiver parameter. -/
def kernel (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (a : Tile s) : ℂ :=
  ∑ e ∈ detectorEvents s y, if j < e.1 then
    detectorWeight s y e * columnResponse s a (e.1-(j+1)) e.2 else 0

/-- No periodic copy of the force cube occurs in the stencil's past box. -/
def outsideBox (s : FixedScaleWall.Factor) (a : Tile s) (x : Point) (n : ℕ) : Prop :=
  ∀ z : Point, |z.1-x.1| ≤ (n : ℤ) → |z.2-x.2| ≤ (n : ℤ) → tilePoint s z ≠ a

private theorem outside_move {s : FixedScaleWall.Factor} {a : Tile s} {x : Point}
    {n : ℕ} {l r : ℤ} (hl : |l| ≤ 1) (hr : |r| ≤ 1) (h : outsideBox s a x (n+1)) :
    outsideBox s a (move x l r) n := by
  intro z h₁ h₂
  apply h z
  · rw [show z.1-x.1 = (z.1-(move x l r).1)+l by simp only [move]; ring]
    refine (abs_add_le _ _).trans ?_
    exact_mod_cast add_le_add h₁ hl
  · rw [show z.2-x.2 = (z.2-(move x l r).2)+r by simp only [move]; ring]
    refine (abs_add_le _ _).trans ?_
    exact_mod_cast add_le_add h₂ hr

private theorem column_state_zero (s : FixedScaleWall.Factor) (a : Tile s)
    (n : ℕ) (x : Point) (h : outsideBox s a x n) :
    let z := ((shift (depthMask s 71))^n) (kick (column s a))
    z.1 x = 0 ∧ z.2 x = 0 := by
  induction n generalizing x with
  | zero =>
    have ha : tilePoint s x ≠ a := h x (by simp) (by simp)
    simp [kick, column, tileSource, ha]
  | succ n ih =>
    let v := ((shift (depthMask s 71))^n) (kick (column s a))
    have hn (l r : ℤ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) := ih (move x l r) (outside_move hl hr h)
    have hx : v.1 x = 0 ∧ v.2 x = 0 := by simpa [move, v] using hn 0 0 (by norm_num) (by norm_num)
    rw [pow_succ', mul_apply_eq_comp]
    change v.2 x = 0 ∧ freeLayer (depthMask s 71) v.2 x-v.1 x = 0
    refine ⟨hx.2, ?_⟩
    have hz (l r : ℤ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) : v.2 (move x l r) = 0 :=
      (hn l r hl hr).2
    change 2*v.2 x-(LayeredWall.h : ℂ)^2*2*spring (depthMask s 71) v.2 x-v.1 x = 0
    simp [spring, restricted, bondLoad, hx.1, hx.2, hz (-1) 0 (by norm_num) (by norm_num),
      hz 1 0 (by norm_num) (by norm_num), hz 0 (-1) (by norm_num) (by norm_num),
      hz 0 1 (by norm_num) (by norm_num), hz (-1) (-1) (by norm_num) (by norm_num),
      hz (-1) 1 (by norm_num) (by norm_num), hz 1 (-1) (by norm_num) (by norm_num),
      hz 1 1 (by norm_num) (by norm_num)]

/-- Drop a force cube exactly when each possibly reached event has
zero detector weight or is outside the cube's native retarded box. -/
theorem kernel_zero_outside_receiver (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (a : Tile s)
    (h : ∀ e ∈ detectorEvents s y, j < e.1 →
      detectorWeight s y e = 0 ∨ outsideBox s a e.2 (e.1-(j+1))) :
    kernel s y j a = 0 := by
  unfold kernel
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hbefore
  · rcases h e he hbefore with hw | hout
    · rw [hw, zero_mul]
    · rw [columnResponse, (column_state_zero s a _ _ hout).2, mul_zero]
  · rfl

theorem kernel_zero_after (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) (a : Tile s)
    (h : ∀ e ∈ detectorEvents s y, j < e.1 → detectorWeight s y e = 0) :
    kernel s y j a = 0 := by
  exact kernel_zero_outside_receiver s y j a fun e he hbefore => Or.inl (h e he hbefore)

theorem drive_source_pairing (s : FixedScaleWall.Factor) (y : ℤ) (f : ℕ → Tile s → ℂ) :
    driveRecord s y (depthMask s 71) (tileSource s 71 f) =
      ∑ j ∈ sourceLayers s, ∑ a : Tile s, kernel s y j a * f j a := by
  classical
  unfold driveRecord FixedScaleScreen.referenceRecord
  simp_rw [response_columns, Finset.mul_sum]
  have hrow (e : ℕ × Point) (he : e ∈ detectorEvents s y) :
      (∑ j ∈ Finset.range e.1, ∑ a : Tile s,
        detectorWeight s y e * (f j a * columnResponse s a (e.1-(j+1)) e.2)) =
      ∑ j ∈ sourceLayers s, ∑ a : Tile s,
        (if j < e.1 then detectorWeight s y e * columnResponse s a (e.1-(j+1)) e.2 else 0) *
          f j a := by
    have ht : e.1 ≤ 7015*(s : ℕ) := by
      have h := (Finset.mem_product.mp he).1
      simp only [Finset.mem_range] at h
      omega
    unfold sourceLayers
    rw [← Finset.sum_subset (Finset.range_mono ht)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range.mp hj, ite_true]
      apply Finset.sum_congr rfl
      intro a _
      ring
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [not_lt_of_ge hj]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [kernel, Finset.sum_mul]

section Backward

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Pull each receiver load back through the centered phase evolution.
The length argument counts the remaining receiver samples. -/
def backward (A : Module.End ℂ V) (load : ℕ → V →ₗ[ℂ] ℂ) :
    ℕ → ℕ → V →ₗ[ℂ] ℂ
  | 0, _ => 0
  | n+1, j => load j + (backward A load n (j+1)).comp A

theorem backward_evaluation (A : Module.End ℂ V) (load : ℕ → V →ₗ[ℂ] ℂ)
    (u f : ℕ → V) (step : ∀ j, u (j+1) = A (u j)+f j) (N : ℕ) :
    (∑ j ∈ Finset.range N, load j (u j)) =
      backward A load N 0 (u 0) +
        ∑ j ∈ Finset.range N, backward A load (N-(j+1)) (j+1) (f j) := by
  let flux j := backward A load (N-j) j (u j)
  have localStep (j : ℕ) (hj : j < N) :
      load j (u j) = flux j-flux (j+1) + backward A load (N-(j+1)) (j+1) (f j) := by
    unfold flux
    nth_rw 1 [show N-j = (N-(j+1))+1 by omega]
    simp only [backward, LinearMap.add_apply, LinearMap.comp_apply, step j, map_add]
    ring
  have summed (m : ℕ) (hm : m ≤ N) :
      (∑ j ∈ Finset.range m, load j (u j)) = flux 0-flux m +
        ∑ j ∈ Finset.range m, backward A load (N-(j+1)) (j+1) (f j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), localStep m (by omega)]
      ring
  simpa only [flux, Nat.sub_zero, Nat.sub_self, backward, LinearMap.zero_apply, sub_zero]
    using summed N le_rfl

end Backward

private def screenLoad (s : FixedScaleWall.Factor) (y : ℤ) (j : ℕ) : Phase →ₗ[ℂ] ℂ where
  toFun := fun z => ∑ x ∈ detectorSites s y, detectorWeight s y (j,x) * z.2 x
  map_add' a b := by
    simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change detectorWeight s y (j,x) * (a*b.2 x) = _
    ring

/-- A backward sweep of the original receiver evaluates the same source
functional as the explicit coordinate kernel. Its terminal load is zero
after the final sample and both initial response layers are empty. -/
theorem drive_backward_pairing (s : FixedScaleWall.Factor) (y : ℤ) (f : Source) :
    driveRecord s y (depthMask s 71) f =
      ∑ j ∈ sourceLayers s,
        backward (shift (depthMask s 71)) (screenLoad s y)
          (7015*(s : ℕ)-j) (j+1) (kick (f j)) := by
  let A := shift (depthMask s 71)
  let u := causalSum A (fun j => kick (f j))
  let N := 7015*(s : ℕ)
  have hu : u 0 = 0 := by simp [u, causalSum]
  have h := backward_evaluation A (screenLoad s y) u (fun j => kick (f j))
    (fun j => causalSum_succ A _ j) (N+1)
  have hend : backward A (screenLoad s y) (N+1-(N+1)) (N+1) (kick (f N)) = 0 := by
    simp [backward]
  rw [hu, map_zero, zero_add] at h
  conv at h => rhs; rw [Finset.sum_range_succ, hend, add_zero]
  unfold driveRecord FixedScaleScreen.referenceRecord detectorEvents
  change (∑ e ∈ Finset.range (N+1) ×ˢ detectorSites s y,
    detectorWeight s y e * response (depthMask s 71) f e.1 e.2) = _
  rw [Finset.sum_product]
  change (∑ j ∈ Finset.range (N+1), screenLoad s y j (u j)) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show N+1-(j+1) = N-j by omega]

def contribution (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (j : ℕ) (a : Tile s) : ℂ :=
  kernel s y j a * tileIllumination s c j a

/-- The centered difference of the fifth-power force factor. In
particular, the polynomial multiplying the density defect is nonnegative. -/
theorem well_gap_midpoint (m δ : ℝ) :
    LayeredWellProduct.well (361+m+δ/2)-LayeredWellProduct.well (361+m-δ/2) =
      (3/19^8)*δ*(5*m^4+(5/2)*m^2*δ^2+δ^4/16) := by
  unfold LayeredWellProduct.well
  ring

/-- On each force cube the actual receiver phase is paired with the
live transverse field. The remaining multiplier is a signed real
live density defect times the native restoring polynomial. -/
theorem contribution_from_density (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (j : ℕ) (a : Tile s) :
    let x := tileRepresentative s a
    let q := liveLayer s c (j+1) x
    let r := LayeredWellProduct.density q.clock q.signal
    let t := (c x)^2
    let m := (r+t)/2-361
    let δ := r-t
    contribution s c y j a =
      (kernel s y j a * depthMask s 71 x * signal s c (j+1) x) *
        ((-(3/19^8)*δ*(5*m^4+(5/2)*m^2*δ^2+δ^4/16) : ℝ) : ℂ) := by
  dsimp only
  let x := tileRepresentative s a
  let q := liveLayer s c (j+1) x
  let r := LayeredWellProduct.density q.clock q.signal
  let t := (c x)^2
  let m := (r+t)/2-361
  let δ := r-t
  have h := well_gap_midpoint m δ
  rw [show 361+m+δ/2 = r by dsimp [m, δ]; ring,
    show 361+m-δ/2 = t by dsimp [m, δ]; ring] at h
  change kernel s y j a * (depthMask s 71 x *
    (-((LayeredWellProduct.well r-LayeredWellProduct.well t : ℝ) : ℂ)) *
    signal s c (j+1) x) =
      (kernel s y j a * depthMask s 71 x * signal s c (j+1) x) *
        ((-(3/19^8)*δ*(5*m^4+(5/2)*m^2*δ^2+δ^4/16) : ℝ) : ℂ)
  rw [h]
  push_cast
  ring

theorem illumination_source_pairing (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    illuminationTone s c y =
      ∑ j ∈ sourceLayers s, ∑ a : Tile s, contribution s c y j a := by
  rw [illuminationTone, ← tile_illumination_is_native s c hc, drive_source_pairing]
  rfl

private theorem linear_sum {ι : Type*} (S : Finset ι) (f g : ι → ℂ) (k : ℝ) (a d : ℂ) :
    linearMargin k a d (∑ i ∈ S, f i) (∑ i ∈ S, g i) =
      ∑ i ∈ S, linearMargin k a d (f i) (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [linearMargin]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [linearMargin, mul_add, Complex.add_re]
    ring

private theorem adverse_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    -(∑ i ∈ S, max (-f i) 0) ≤ ∑ i ∈ S, f i := by
  rw [neg_le, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => le_max_left _ _

/-- Group force cubes before discarding favorable signs. This keeps local
interference inside each band while requiring no cancellation between bands. -/
def bandRecord {ι : Type*} [Fintype ι] [DecidableEq ι] (s : FixedScaleWall.Factor)
    (c : Point → ℝ) (y : ℤ) (band : Tile s → ι) (j : ℕ) (i : ι) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => band a = i), contribution s c y j a

theorem illumination_band_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) (band : Tile s → ι)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    illuminationTone s c y =
      ∑ j ∈ sourceLayers s, ∑ i : ι, bandRecord s c y band j i := by
  rw [illumination_source_pairing s c y hc]
  apply Finset.sum_congr rfl
  intro j _
  exact (Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (band a))
    (contribution s c y j)).symm

def bandLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (s : FixedScaleWall.Factor)
    (c : Point → ℝ) (b d : ℤ) (k : ℝ) (band : Tile s → ι) : ℝ :=
  ∑ j ∈ sourceLayers s, ∑ i : ι, max
    (-(linearMargin k (untouchedTone s c b) (untouchedTone s c d)
      (bandRecord s c b band j i) (bandRecord s c d band j i))) 0

def bandQuadrature {ι : Type*} [Fintype ι] [DecidableEq ι] (s : FixedScaleWall.Factor)
    (c : Point → ℝ) (y : ℤ) (band : Tile s → ι) (project : ℂ → ℝ) : ℝ :=
  ∑ j ∈ sourceLayers s, ∑ i : ι, |project (bandRecord s c y band j i)|

theorem receiver_band_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ)
    (band : Tile s → ι) (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    -bandLinear s c b d k band ≤ signedIllumination s c b d k ∧
    |realIllumination s c d| ≤ bandQuadrature s c d band Complex.re ∧
    |imaginaryIllumination s c d| ≤ bandQuadrature s c d band Complex.im := by
  have hb := illumination_band_pairing s c b band hc
  have hd := illumination_band_pairing s c d band hc
  constructor
  · rw [← signed_illumination_is_exact, hb, hd, linear_sum]
    simp_rw [linear_sum]
    rw [bandLinear, neg_le, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => neg_le.mp (adverse_bound Finset.univ _)
  · have hr := congrArg Complex.re (illumination_tone_as_signed_sum s c d)
    have hi := congrArg Complex.im (illumination_tone_as_signed_sum s c d)
    simp only [Complex.re_sum] at hr
    simp only [Complex.im_sum] at hi
    change (illuminationTone s c d).re = realIllumination s c d at hr
    change (illuminationTone s c d).im = imaginaryIllumination s c d at hi
    constructor
    · rw [← hr, hd]
      simp only [Complex.re_sum, bandQuadrature]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    · rw [← hi, hd]
      simp only [Complex.im_sum, bandQuadrature]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)

def bandCost {ι : Type*} [Fintype ι] [DecidableEq ι] (s : FixedScaleWall.Factor)
    (c : Point → ℝ) (b d : ℤ) (k : ℝ) (band : Tile s → ι) : ℝ :=
  bandLinear s c b d k band+(bandQuadrature s c d band Complex.re)^2+
    (bandQuadrature s c d band Complex.im)^2

theorem raw_margin_lower_from_source_bands {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : FixedScaleWall.Factor) (c : Point → ℝ) (b d : ℤ) (k : ℝ) (band : Tile s → ι)
    (hk : 0 ≤ k) (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    margin k (untouchedTone s c b) (untouchedTone s c d)-bandCost s c b d k band ≤
      margin k (rawScreen s c b) (rawScreen s c d) := by
  have hb := receiver_band_bounds s c b d k band hc
  have hr := pow_le_pow_left₀ (abs_nonneg _) hb.2.1 2
  have hi := pow_le_pow_left₀ (abs_nonneg _) hb.2.2 2
  rw [sq_abs] at hr hi
  rw [raw_margin_illumination_identity, dark_cost_as_signed_quadratures s c d]
  unfold bandCost
  linarith only [hb.1, hr, hi, mul_nonneg hk (Complex.normSq_nonneg (illuminationTone s c b))]

/-- A positive relative floor on the three same-history reserves after
paying the source costs protects the raw fringe throughout refinement.
This does not require the absolute power scale to stay fixed. -/
theorem raw_fringe_eventually_of_source_bands {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ) (band : ∀ n, Tile (s n) → ι)
    (floor : ℝ) (hp : 0 < floor)
    (hc : ∀ n x, c n (FixedScaleWall.wrap (s n) x) = c n x)
    (hcenter : ∀ᶠ n in atTop, rawScreen (s n) (c n) 0 ≠ 0)
    (h : ∀ᶠ n in atTop, ∀ (b : ℤ) (k : ℝ), (b = 0 ∧ k = 1/50) ∨
      ((b = 18 ∨ b = 20) ∧ k = 1) →
      bandCost (s n) (c n) b 19 k (band n) + floor*Complex.normSq (rawScreen (s n) (c n) 0) ≤
        margin k (untouchedTone (s n) (c n) b) (untouchedTone (s n) (c n) 19)) :
    ∀ᶠ n in atTop, rawDarkFringe (s n) (c n) := by
  filter_upwards [h, hcenter] with n hn hnonzero
  have hp' := mul_pos hp (Complex.normSq_pos.mpr hnonzero)
  have bound (b : ℤ) (k : ℝ) (hk : 0 ≤ k)
      (hb : (b = 0 ∧ k = 1/50) ∨ ((b = 18 ∨ b = 20) ∧ k = 1)) :
      0 < margin k (rawScreen (s n) (c n) b) (rawScreen (s n) (c n) 19) := by
    linarith only [raw_margin_lower_from_source_bands (s n) (c n) b 19 k (band n) hk (hc n),
      hn b k hb, hp']
  have h₀ := bound 0 (1/50) (by norm_num) (Or.inl ⟨rfl, rfl⟩)
  have h₁ := bound 18 1 (by norm_num) (Or.inr ⟨Or.inl rfl, rfl⟩)
  have h₂ := bound 20 1 (by norm_num) (Or.inr ⟨Or.inr rfl, rfl⟩)
  unfold rawDarkFringe margin at *
  exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂]⟩

end
end YoungInterference.ReceiverSourcePairing
