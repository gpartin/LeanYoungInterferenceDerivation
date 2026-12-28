/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ScreenSourceLimits

/-! # Scaled axial well of the dark layered preparation -/
namespace YoungInterference.DarkExteriorDecay

open SlitSheet Filter
open scoped Topology

noncomputable section

def box (x : Point) (R : ℤ) : Finset Point :=
  (Finset.Icc (x.1-R) (x.1+R)).product (Finset.Icc (x.2-R) (x.2+R))

private theorem mem_box (x y : Point) (R : ℤ) :
    y ∈ box x R ↔ x.1-R ≤ y.1 ∧ y.1 ≤ x.1+R ∧ x.2-R ≤ y.2 ∧ y.2 ≤ x.2+R := by
  unfold box
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
    exact ⟨ha₁, ha₂, hb₁, hb₂⟩
  · rintro ⟨ha₁, ha₂, hb₁, hb₂⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, ha₂⟩, Finset.mem_Icc.mpr ⟨hb₁, hb₂⟩⟩

private def penalty (x y : Point) (R : ℤ) (M : ℝ) : ℝ :=
  M/(R : ℝ)^2*(((y.1 : ℤ) : ℝ)-(x.1 : ℝ))^2 +
    M/(R : ℝ)^2*(((y.2 : ℤ) : ℝ)-(x.2 : ℝ))^2

private theorem penalty_bond (x y : Point) (R : ℤ) (M : ℝ) :
    bondLoad (fun z => penalty x z R M) y = -24*(M/(R : ℝ)^2) := by
  unfold bondLoad penalty move
  push_cast
  ring

private theorem boundary_penalty (x z : Point) (R : ℤ) (hR : 0 < R)
    (M : ℝ) (hM : 0 ≤ M) (he :
      z.1 = x.1-R ∨ z.1 = x.1+R ∨ z.2 = x.2-R ∨ z.2 = x.2+R) :
    M ≤ penalty x z R M := by
  have hRn : (R : ℝ)^2 ≠ 0 := by exact pow_ne_zero 2 (by exact_mod_cast hR.ne')
  have hnon : 0 ≤ M/(R : ℝ)^2 := by positivity
  have hprod : M/(R : ℝ)^2*(R : ℝ)^2 = M := div_mul_cancel₀ _ hRn
  rcases he with h | h | h | h
  · have hd : (z.1 : ℝ)-(x.1 : ℝ) = -(R : ℝ) := by exact_mod_cast (show z.1-x.1 = -R by omega)
    unfold penalty
    rw [hd, neg_sq, hprod]
    exact le_add_of_nonneg_right (by positivity)
  · have hd : (z.1 : ℝ)-(x.1 : ℝ) = (R : ℝ) := by exact_mod_cast (show z.1-x.1 = R by omega)
    unfold penalty
    rw [hd, hprod]
    exact le_add_of_nonneg_right (by positivity)
  · have hd : (z.2 : ℝ)-(x.2 : ℝ) = -(R : ℝ) := by exact_mod_cast (show z.2-x.2 = -R by omega)
    unfold penalty
    rw [hd, neg_sq, hprod]
    exact le_add_of_nonneg_left (by positivity)
  · have hd : (z.2 : ℝ)-(x.2 : ℝ) = (R : ℝ) := by exact_mod_cast (show z.2-x.2 = R by omega)
    unfold penalty
    rw [hd, hprod]
    exact le_add_of_nonneg_left (by positivity)

/-- A quadratic barrier controls the fifth-power defect by the upper
envelope on a material-free C19 square. -/
theorem box_force_bound (u : Point → ℝ) (x : Point) (R : ℤ) (hR : 0 < R)
    (k M : ℝ) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hu : ∀ z, 0 ≤ u z) (hupper : ∀ z ∈ box x R, u z ≤ M)
    (hforce : ∀ z ∈ box x R, bondLoad u z ≤ -k*(u z)^5) :
    k*(u x)^5 ≤ 24*M/(R : ℝ)^2 := by
  classical
  obtain hzero | hpos := (hu x).eq_or_lt
  · rw [← hzero]
    simpa only [zero_pow (by decide : 5 ≠ 0), mul_zero] using
      (show 0 ≤ 24*M/(R : ℝ)^2 by positivity)
  have hx : x ∈ box x R := (mem_box ..).2 (by omega)
  let shifted : Point → ℝ := fun y => u y-penalty x y R M
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (box x R) shifted ⟨x, hx⟩
  have hcenter : shifted x = u x := by simp [shifted, penalty]
  have hzm : u x ≤ shifted z := hcenter ▸ hmax x hx
  have hnorm : 0 ≤ penalty x z R M := by unfold penalty; positivity
  have huz : u x ≤ u z := hzm.trans (sub_le_self _ hnorm)
  have hi := (mem_box ..).mp hz
  have hinside : x.1-R < z.1 ∧ z.1 < x.1+R ∧ x.2-R < z.2 ∧ z.2 < x.2+R := by
    by_contra! hn
    have he : z.1 = x.1-R ∨ z.1 = x.1+R ∨ z.2 = x.2-R ∨ z.2 = x.2+R := by omega
    have hp := boundary_penalty x z R hR M hM he
    have huM := hupper z hz
    change u x ≤ u z-penalty x z R M at hzm
    linarith
  have hneighbor (i j : ℤ) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
      shifted (move z i j) ≤ shifted z := by
    apply hmax
    apply (mem_box ..).2
    change x.1-R ≤ z.1+i ∧ z.1+i ≤ x.1+R ∧ x.2-R ≤ z.2+j ∧ z.2+j ≤ x.2+R
    omega
  have hload : 0 ≤ bondLoad shifted z := by
    unfold bondLoad
    linarith only [hneighbor (-1) 0 (by decide) (by decide),
      hneighbor 1 0 (by decide) (by decide), hneighbor 0 (-1) (by decide) (by decide),
      hneighbor 0 1 (by decide) (by decide), hneighbor (-1) (-1) (by decide) (by decide),
      hneighbor (-1) 1 (by decide) (by decide), hneighbor 1 (-1) (by decide) (by decide),
      hneighbor 1 1 (by decide) (by decide)]
  have hsplit : bondLoad shifted z = bondLoad u z - bondLoad (fun y => penalty x y R M) z := by
    unfold bondLoad shifted
    ring
  rw [hsplit, penalty_bond] at hload
  have hfz := hforce z hz
  calc
    k*(u x)^5 ≤ k*(u z)^5 := by gcongr
    _ ≤ 24*M/(R : ℝ)^2 := by rw [mul_div_assoc]; linarith only [hload, hfz]

def dent (c : Point → ℝ) (x : Point) : ℝ := 19-c x

def wellWeight : ℝ := 1/(2*19^8)

theorem dark_dent_load (s : FixedScaleWall.Factor) (c : Point → ℝ) (x : Point)
    (hlo : 7 ≤ c x) (hhi : c x ≤ 19) (hb : FixedScaleWall.AxiallyBalanced s c)
    (hm : FixedScaleWall.matter s x = 0) :
    bondLoad (dent c) x ≤ -wellWeight*(dent c x)^5 := by
  have hbc := hb x
  rw [hm] at hbc
  change (0^2 + LayeredWellProduct.well (c x^2))*c x + 2*bondLoad c x = 0 at hbc
  have hf : c x^2-361 = -(19-c x)*(19+c x) := by ring
  have hload : bondLoad (dent c) x = -bondLoad c x := by
    unfold dent bondLoad
    ring
  have hcoeff : 1 ≤ 3*(19+c x)^5*c x := by
    have hc : 1 ≤ c x := by linarith
    have hc' : 1 ≤ 19+c x := by linarith
    calc
      1 = 3*(1:ℝ)^5*1/3 := by norm_num
      _ ≤ 3*(1:ℝ)^5*1 := by norm_num
      _ ≤ _ := by gcongr
  have hnon : 0 ≤ (dent c x)^5 := by unfold dent; positivity
  have hineq := mul_le_mul_of_nonneg_right hcoeff hnon
  rw [hload]
  unfold LayeredWellProduct.well at hbc
  have hpoly : (c x^2-361)^5 = -(19-c x)^5*(19+c x)^5 := by
    rw [hf, mul_pow]
    ring
  rw [hpoly] at hbc
  norm_num [wellWeight] at hbc ⊢
  unfold dent at hineq ⊢
  nlinarith only [hbc, hineq]

private theorem well_abs_le_dent (a : ℝ) (ha : 7 ≤ a) (hhi : a ≤ 19) :
    |LayeredWellProduct.well (a^2)| ≤ (3*38^5/19^8)*(19-a)^5 := by
  have hn : 0 ≤ 19-a := by linarith
  have hp : 0 ≤ 19+a := by linarith
  have hle : 19+a ≤ 38 := by linarith
  have hfact : a^2-361 = -(19-a)*(19+a) := by ring
  unfold LayeredWellProduct.well
  rw [hfact, abs_div, abs_mul, abs_pow, abs_mul, abs_neg,
    abs_of_nonneg hn, abs_of_nonneg hp]
  norm_num
  have hh := pow_le_pow_left₀ hp hle 5
  have hbound := mul_le_mul_of_nonneg_left hh (pow_nonneg hn 5)
  linarith only [hbound]

/-- First apply the barrier with a global cap of 12. Applying it again
with the smaller cap on the inner square makes the dark restoring load
vanish even after the inverse-pitch-squared factor. -/
theorem scaled_dark_well_bound (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hlo : ∀ z, 7 ≤ c z) (hhi : ∀ z, c z ≤ 19) (hb : FixedScaleWall.AxiallyBalanced s c)
    (x : Point) (R : ℤ) (hR : 0 < R)
    (hm : ∀ z ∈ box x (2*R), FixedScaleWall.matter s z = 0) :
    ∃ M ∈ Set.Icc (0:ℝ) 12, M^5 ≤ (288/wellWeight)/(R : ℝ)^2 ∧
      (R : ℝ)^2 * |LayeredWellProduct.well ((c x)^2)| ≤
        ((3*38^5/19^8)*(24/wellWeight))*M := by
  have hx : x ∈ box x R := (mem_box ..).2 (by omega)
  classical
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (box x R) (dent c) ⟨x, hx⟩
  have hnon (z : Point) : 0 ≤ dent c z := by unfold dent; linarith [hhi z]
  have hcap (z : Point) : dent c z ≤ 12 := by unfold dent; linarith [hlo z]
  have hforce (y : Point) (hy : y ∈ box x (2*R)) :=
    dark_dent_load s c y (hlo y) (hhi y) hb (hm y hy)
  have hsub (q : Point) (hq : q ∈ box x R) (y : Point) (hy : y ∈ box q R) :
      y ∈ box x (2*R) := by
    have hq' := (mem_box ..).mp hq
    have hy' := (mem_box ..).mp hy
    exact (mem_box ..).2 (by omega)
  have hwt : 0 < wellWeight := by norm_num [wellWeight]
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hden : (R : ℝ)^2 ≠ 0 := pow_ne_zero 2 hp.ne'
  have first := box_force_bound (dent c) z R hR wellWeight 12 hwt.le (by norm_num)
    hnon (fun y _ => hcap y) (fun y hy => hforce y (hsub z hz y hy))
  have second := box_force_bound (dent c) x R hR wellWeight (dent c z) hwt.le (hnon z)
    hnon hmax (fun y hy => hforce y (hsub x hx y hy))
  refine ⟨dent c z, ⟨hnon z, hcap z⟩, ?_, ?_⟩
  · calc
      (dent c z)^5 ≤ (24*12/(R : ℝ)^2)/wellWeight :=
        (le_div_iff₀ hwt).2 (by linarith only [first])
      _ = _ := by ring
  · have hw := well_abs_le_dent (c x) (hlo x) (hhi x)
    have hscaled : (R : ℝ)^2*(dent c x)^5 ≤ (24/wellWeight)*dent c z := by
      have hmoved := mul_le_mul_of_nonneg_right second (sq_nonneg (R : ℝ))
      rw [div_mul_cancel₀ _ hden] at hmoved
      calc
        (R : ℝ)^2*(dent c x)^5 = (dent c x)^5*(R : ℝ)^2 := by ring
        _ ≤ 24*dent c z/wellWeight := (le_div_iff₀ hwt).2 (by linarith only [hmoved])
        _ = (24/wellWeight*dent c z) := by ring
    calc
      _ ≤ (R : ℝ)^2*((3*38^5/19^8)*(dent c x)^5) := by
        apply mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = (3*38^5/19^8)*((R : ℝ)^2*(dent c x)^5) := by ring
      _ ≤ (3*38^5/19^8)*((24/wellWeight)*dent c z) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = _ := by ring

theorem scaled_dark_well_vanishes (c : ℕ → Point → ℝ)
    (hlo : ∀ n z, 7 ≤ c n z) (hhi : ∀ n z, c n z ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (x : ℕ → Point) (hm : ∀ n z, z ∈ box (x n) (2*(n.succPNat : ℤ)) →
      FixedScaleWall.matter n.succPNat z = 0) :
    Tendsto (fun n : ℕ => (n.succPNat : ℝ)^2 *
      LayeredWellProduct.well ((c n (x n))^2)) atTop (𝓝 0) := by
  choose M hM hpow hscaled using fun n : ℕ =>
    scaled_dark_well_bound n.succPNat (c n) (hlo n) (hhi n) (hb n)
      (x n) n.succPNat (by exact_mod_cast n.succPNat.pos) (hm n)
  have hpitch := FixedScaleWall.pitch_tendsTo_zero
  have hp0 : Tendsto (fun n : ℕ => (288/wellWeight)/(n.succPNat : ℝ)^2) atTop (𝓝 0) := by
    have hf := (hpitch.pow 2).const_mul (288/wellWeight)
    have he (n : ℕ) : (288/wellWeight)*(FixedScaleWall.spatialPitch n.succPNat)^2 =
        (288/wellWeight)/(n.succPNat : ℝ)^2 := by
      rw [FixedScaleWall.spatialPitch, div_pow, one_pow, ← mul_div_assoc, mul_one]
    simpa only [he, zero_pow (by decide : 2 ≠ 0), mul_zero] using hf
  have hM0 : Tendsto M atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hε₅ : 0 < ε^5 := pow_pos hε 5
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp0 (ε^5) hε₅
    refine ⟨N, fun n hn => ?_⟩
    have hlarge := hN n hn
    have hnon : 0 ≤ (288/wellWeight)/(n.succPNat : ℝ)^2 := by unfold wellWeight; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon] at hlarge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM n).1]
    by_contra! hεM
    have hεp := pow_le_pow_left₀ hε.le hεM 5
    have hpn := hpow n
    push_cast at hpn
    exact (not_lt_of_ge (hεp.trans hpn)) hlarge
  apply squeeze_zero_norm (a := fun n => ((3*38^5/19^8)*(24/wellWeight))*M n)
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    push_cast at hscaled
    exact hscaled n
  · simpa only [mul_zero] using hM0.const_mul ((3*38^5/19^8)*(24/wellWeight))

theorem dark_well_vanishes_at_screen (c : ℕ → Point → ℝ)
    (hlo : ∀ n z, 7 ≤ c n z) (hhi : ∀ n z, c n z ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n)) (y : ℕ → ℤ) :
    Tendsto (fun n : ℕ => (n.succPNat : ℝ)^2 *
      LayeredWellProduct.well ((c n (y n, 170*(n.succPNat : ℤ)))^2)) atTop (𝓝 0) := by
  apply scaled_dark_well_vanishes c hlo hhi hb (fun n => (y n, 170*(n.succPNat : ℤ)))
  intro n z hz
  have hz' := (mem_box ..).mp hz
  let r : ℤ := n.succPNat
  have hr : 0 < r := by
    change (0:ℤ) < (n.succPNat : ℤ)
    exact_mod_cast n.succPNat.pos
  have hzlower : 168*r ≤ z.2 := by omega
  have hzupper : z.2 ≤ 172*r := by omega
  have hwrap : (FixedScaleWall.wrap n.succPNat z).2 = z.2 := by
    change z.2 % (390*r) = z.2
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hno (a : ℤ) (ha : a ≤ 70) :
      ¬ FixedScaleWall.filledLayer n.succPNat z.2 a := by
    intro h
    change -r ≤ 2*(z.2-a*r) ∧ 2*(z.2-a*r) < r at h
    have hbound : a*r ≤ 70*r := mul_le_mul_of_nonneg_right ha hr.le
    omega
  unfold FixedScaleWall.matter
  rw [hwrap]
  simp [hno 60 (by decide), hno 65 (by decide), hno 70 (by decide)]

end
end YoungInterference.DarkExteriorDecay
