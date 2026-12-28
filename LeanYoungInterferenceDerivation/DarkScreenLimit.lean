/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ExteriorStability
import LeanYoungInterferenceDerivation.DarkExteriorDecay

/-! # Vanishing of the dark startup coefficient after screen propagation -/
namespace YoungInterference.DarkScreenLimit

open ExteriorScreen ExteriorStability SlitSheet Filter
open scoped Topology

noncomputable section

def darkTileWell (s : FixedScaleWall.Factor) (c : Point → ℝ) (x : Tile s) : ℝ :=
  tileMask s 71 x * LayeredWellProduct.well ((c (tileRepresentative s x))^2)

private theorem tile_point_representative (s : FixedScaleWall.Factor) (x : Tile s) :
    tilePoint s (tileRepresentative s x) = x := by
  apply Prod.ext <;> simp [tilePoint, tileRepresentative]

private theorem representative_exterior (s : FixedScaleWall.Factor) (x : Tile s)
    (h : tileMask s 71 x = 1) :
    71*(s : ℤ) ≤ (FixedScaleWall.wrap s (tileRepresentative s x)).2 := by
  rw [← tile_representative_wrap, tile_point_representative]
  change 71*(s : ℤ) ≤ (x.2.val : ℤ)
  by_contra! hn
  have ho : tileMask s 71 x = 0 := by
    unfold tileMask
    rw [ite_eq_right (not_le.mpr hn)]
  rw [ho] at h
  norm_num at h

private theorem screen_center_exterior (s : FixedScaleWall.Factor) :
    71*(s : ℤ) ≤ (FixedScaleWall.wrap s (0,170*(s : ℤ))).2 := by
  have h : 0 < (s : ℤ) := by exact_mod_cast s.pos
  change 71*(s : ℤ) ≤ (170*(s : ℤ)) % (390*(s : ℤ))
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem dark_uniform_envelope (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n x, |darkTileWell n.succPNat (c n) x| ≤ δ n/(n.succPNat : ℝ)^2 := by
  classical
  have hmax (n : ℕ) :
      ∃ x : Tile n.succPNat, ∀ z : Tile n.succPNat,
        |darkTileWell n.succPNat (c n) z| ≤ |darkTileWell n.succPNat (c n) x| := by
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Tile n.succPNat))
      (fun z => |darkTileWell n.succPNat (c n) z|) Finset.univ_nonempty
    exact ⟨x, fun z => hx z (Finset.mem_univ _)⟩
  choose z hz using hmax
  let choosePoint (n : ℕ) : Point :=
    if tileMask n.succPNat 71 (z n) = 1 then tileRepresentative n.succPNat (z n)
    else (0,170*(n.succPNat : ℤ))
  have hx (n : ℕ) : 71*(n.succPNat : ℤ) ≤ (FixedScaleWall.wrap n.succPNat (choosePoint n)).2 := by
    unfold choosePoint
    split
    · exact representative_exterior _ _ ‹_›
    · exact screen_center_exterior _
  let δ (n : ℕ) := (n.succPNat : ℝ)^2*|darkTileWell n.succPNat (c n) (z n)|
  have hδ (n : ℕ) : 0 ≤ δ n := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_, fun n x => ?_⟩
  · have ht := (DarkExteriorDecay.dark_well_vanishes_throughout_exterior c hlo hhi hb hp choosePoint hx).norm
    simp only [Real.norm_eq_abs, abs_zero] at ht
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hδ n), abs_mul, abs_of_nonneg (sq_nonneg _)]
    rcases tile_mask_binary n.succPNat 71 (z n) with hz₀ | hz₁
    · simp only [δ, darkTileWell, hz₀, zero_mul, abs_zero, mul_zero]
      positivity
    · simp [δ, darkTileWell, choosePoint, hz₁]
  · have hs : (n.succPNat : ℝ) ≠ 0 := by exact_mod_cast n.succPNat.ne_zero
    unfold δ
    rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs)]
    exact hz n x

/-- It suffices to bound the measured cumulative spatial norm of the
live multiplier, without a pointwise cap. -/
theorem dark_source_vanishes_of_accumulated_l2 (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (g : ∀ n, ℕ → Tile n.succPNat → ℂ) (M : ℝ)
    (hg : ∀ n, (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), tileL2 n.succPNat (g n j))
      ≤ M*(n.succPNat : ℝ)^2) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (tileSource n.succPNat 71 (fun j x => (darkTileWell n.succPNat (c n) x : ℂ)*g n j x)))
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hlim,hwell⟩ := dark_uniform_envelope c hlo hhi hb hp
  apply squeeze_zero_norm (a := fun n => (receiverWorkConstant*M)*δ n)
  · intro n
    refine (raw_drive_accumulated_l2 _ _ _).trans ?_
    have hc : 0 ≤ receiverWorkConstant := by norm_num [receiverWorkConstant, LayeredWall.h]
    have hs : (n.succPNat : ℝ) ≠ 0 := by exact_mod_cast n.succPNat.ne_zero
    have hδs := div_nonneg (hδ n) (sq_nonneg (n.succPNat : ℝ))
    have hsum : (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)),
        tileL2 n.succPNat (fun x => (darkTileWell n.succPNat (c n) x : ℂ)*g n j x)) ≤ M*δ n := calc
      _ ≤ ∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), (δ n/(n.succPNat : ℝ)^2)*tileL2 n.succPNat (g n j) := by
        apply Finset.sum_le_sum
        intro j _
        apply tileL2_mul_le _ _ _ _ hδs
        intro x
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hwell n x
      _ ≤ (δ n/(n.succPNat : ℝ)^2)*(M*(n.succPNat : ℝ)^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hg n) hδs
      _ = M*δ n := by field_simp
    calc
      _ ≤ receiverWorkConstant*(M*δ n) := mul_le_mul_of_nonneg_left hsum hc
      _ = (receiverWorkConstant*M)*δ n := by rw [mul_assoc]
  · simpa only [mul_zero] using hlim.const_mul (receiverWorkConstant*M)

/-- The contribution obtained by multiplying the initial dark axial
well by any uniformly bounded periodic signal goes to zero at the same
raw screen. The multiplier may come from the illuminated flight. -/
theorem dark_source_vanishes_at_raw_screen (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (g : ∀ n, ℕ → Tile n.succPNat → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hg : ∀ n j x, ‖g n j x‖ ≤ M) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (tileSource n.succPNat 71 (fun j x => (darkTileWell n.succPNat (c n) x : ℂ)*g n j x)))
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hlim,hwell⟩ := dark_uniform_envelope c hlo hhi hb hp
  refine raw_drive_vanishes_of_scaled_bound (fun n => n.succPNat) y _
    (fun n => M*δ n) (fun n => mul_nonneg hM (hδ n)) ?_ ?_
  · simpa only [mul_zero] using hlim.const_mul M
  · intro n j x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (δ n/(n.succPNat : ℝ)^2)*M :=
        mul_le_mul (hwell n x) (hg n j x) (norm_nonneg _) (div_nonneg (hδ n) (sq_nonneg _))
      _ = M*δ n/(n.succPNat : ℝ)^2 := by ring

def darkWellSource (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x => depthMask s 71 x * (-(LayeredWellProduct.well ((c x)^2) : ℂ)) *
    signal s c (j+1) x

def illuminatedWellSource (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun j x =>
    let q := liveLayer s c (j+1) x
    let density := LayeredWellProduct.density q.clock q.signal
    depthMask s 71 x * (-((LayeredWellProduct.well density -
      LayeredWellProduct.well ((c x)^2) : ℝ) : ℂ)) * signal s c (j+1) x

/-- This split uses the initial coefficient and the live fields from
one flight. It is an identity of forces, with no control history. -/
theorem native_well_source_split (s : FixedScaleWall.Factor) (c : Point → ℝ) :
    wellSource (depthMask s 71) s c = darkWellSource s c+illuminatedWellSource s c := by
  funext n x
  simp only [wellSource, wellLoad, darkWellSource, illuminatedWellSource, restricted,
    signal, Function.comp_apply, Pi.add_apply, Complex.ofReal_sub]
  ring

theorem native_dark_tile_source (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hp : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    tileSource s 71 (fun j z => (darkTileWell s c z : ℂ) *
      (-signal s c (j+1) (tileRepresentative s z))) = darkWellSource s c := by
  funext j x
  have hid : depthMask s 71 x*depthMask s 71 x = depthMask s 71 x := by
    linear_combination exterior_mask_binary s 71 x
  have hs :
      signal s c (j+1) (FixedScaleWall.wrap s x) = signal s c (j+1) x :=
    congrArg SlitPlanar.Cell.signal (native_flight_wrap s c hp (j+1) x)
  simp only [tileSource, darkTileWell, tile_representative_wrap, hp, tile_mask_lifts,
    Complex.ofReal_mul, hs, darkWellSource, ← mul_assoc, hid, mul_neg, neg_mul]

theorem native_dark_component_vanishes (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hsignal : ∀ n j x, ‖signal n.succPNat (c n) (j+1) x‖ ≤ M) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (darkWellSource n.succPNat (c n))) atTop (𝓝 0) := by
  let g := fun (n j : ℕ) (z : Tile n.succPNat) =>
    -signal n.succPNat (c n) (j+1) (tileRepresentative n.succPNat z)
  have hg (n j x) : ‖g n j x‖ ≤ M := by
    simpa only [g, norm_neg] using hsignal n j (tileRepresentative n.succPNat x)
  have h := dark_source_vanishes_at_raw_screen c hlo hhi hb hp y g M hM hg
  refine h.congr' (Eventually.of_forall fun n => ?_)
  congr 1
  exact native_dark_tile_source n.succPNat (c n) (hp n)

theorem native_restoring_limit_iff_of_dark_vanishes (c : ℕ → Point → ℝ)
    (y : ℤ) (L : ℂ)
    (hd : Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (darkWellSource n.succPNat (c n))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (wellSource (depthMask n.succPNat 71) n.succPNat (c n))) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (illuminatedWellSource n.succPNat (c n))) atTop (𝓝 L) := by
  have he (n : ℕ) :
      driveRecord n.succPNat y (depthMask n.succPNat 71)
        (wellSource (depthMask n.succPNat 71) n.succPNat (c n)) =
        driveRecord n.succPNat y (depthMask n.succPNat 71) (darkWellSource n.succPNat (c n))+
        driveRecord n.succPNat y (depthMask n.succPNat 71) (illuminatedWellSource n.succPNat (c n)) := by
    rw [native_well_source_split, driveRecord_add]
  constructor
  · intro h
    have hl := h.sub hd
    simp only [sub_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    rw [he]
    ring
  · intro h
    have hl := hd.add h
    simp only [zero_add] at hl
    exact hl.congr' (Eventually.of_forall fun n => (he n).symm)

theorem native_restoring_limit_iff_illuminated (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hsignal : ∀ n j x, ‖signal n.succPNat (c n) (j+1) x‖ ≤ M) (L : ℂ) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (wellSource (depthMask n.succPNat 71) n.succPNat (c n))) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (illuminatedWellSource n.succPNat (c n))) atTop (𝓝 L) :=
  native_restoring_limit_iff_of_dark_vanishes c y L
    (native_dark_component_vanishes c hlo hhi hb hp y M hM hsignal)

end
end YoungInterference.DarkScreenLimit
