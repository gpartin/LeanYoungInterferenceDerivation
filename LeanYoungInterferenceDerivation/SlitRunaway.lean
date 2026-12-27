/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitSheet
import LeanYoungInterferenceDerivation.SlitScreenGate

/-! # Large-field escape for the exact live V3.7 slit history -/

namespace YoungInterference.SlitRunaway

open SlitPlanar SlitSheet LiveSlits SlitDirectional
open Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

noncomputable section

def psiSq (a : Cell ℝ) : ℝ := a.matter^2+a.matterSide^2
def chiSq (a : Cell ℝ) : ℝ := a.clock^2+a.signal^2
def size (a : Cell ℝ) : ℝ := max (psiSq a) (chiSq a)

private theorem psi_nonneg (a : Cell ℝ) : 0 ≤ psiSq a := by unfold psiSq; positivity
private theorem chi_nonneg (a : Cell ℝ) : 0 ≤ chiSq a := by unfold chiSq; positivity

private def psiDot (a b : Cell ℝ) : ℝ := a.matter*b.matter+a.matterSide*b.matterSide
private def chiDot (a b : Cell ℝ) : ℝ := a.clock*b.clock+a.signal*b.signal
private def well (s : ℝ) : ℝ := 3*(s-361)^5/19^8

private theorem square_cap {q : Cell ℝ} {M : ℝ} (h : size q ≤ M) :
    psiSq q ≤ M ∧ chiSq q ≤ M := max_le_iff.mp h

private theorem area_sq {q : Cell ℝ} {M : ℝ} (h : size q ≤ M) (hM : 0 ≤ M) :
    (area q)^2 ≤ M^2 := by
  have hd : (area q)^2 + (psiDot q ⟨q.clock,q.signal,0,0⟩)^2 = psiSq q*chiSq q := by
    simp [area, psiDot, psiSq, chiSq]
    ring
  have hp := square_cap h
  have hm : psiSq q*chiSq q ≤ M^2 := by
    rw [pow_two]
    exact mul_le_mul hp.1 hp.2 (chi_nonneg q) hM
  nlinarith only [hd, hm, sq_nonneg (psiDot q ⟨q.clock,q.signal,0,0⟩)]

/-- Each projected area bond is bounded below by the squared area at its
neighbor. This retains the signed contribution of the reciprocal force. -/
theorem area_floor (q : Point → Cell ℝ) (x : Point) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, size (q y) ≤ M) :
    -5*M^2 ≤ area (q x)*bondLoad (area ∘ q) x := by
  have half (a b : ℤ) :
      -M^2 ≤ 4*area (q x)*(area (q x)-area (q (move x a b))) := by
    have hcap := area_sq (h (move x a b)) hM
    nlinarith only [hcap, sq_nonneg (2*area (q x)-area (q (move x a b)))]
  unfold bondLoad
  simp only [Function.comp_apply]
  nlinarith only [half (-1) 0, half 1 0, half 0 (-1), half 0 1,
    half (-1) (-1), half (-1) 1, half 1 (-1), half 1 1]

private theorem spring_floor (q : Point → Cell ℝ) (x : Point) {M : ℝ}
    (h : ∀ y, size (q y) ≤ M) :
    20*(chiSq (q x)-M) ≤ (q x).clock*bondLoad (Cell.clock ∘ q) x +
      (q x).signal*bondLoad (Cell.signal ∘ q) x := by
  have link (a b : ℤ) : 2*chiDot (q x) (q (move x a b)) ≤ chiSq (q x)+M := by
    have hc := (square_cap (h (move x a b))).2
    unfold chiSq at hc ⊢
    unfold chiDot
    nlinarith only [hc, sq_nonneg ((q x).clock-(q (move x a b)).clock),
      sq_nonneg ((q x).signal-(q (move x a b)).signal)]
  have hu : 20*(chiSq (q x)-M) ≤ 2*((q x).clock*bondLoad (Cell.clock ∘ q) x +
      (q x).signal*bondLoad (Cell.signal ∘ q) x) := by
    simp only [bondLoad, Function.comp_apply, chiSq] at ⊢
    simp only [chiDot,chiSq] at link
    nlinarith only [link (-1) 0, link 1 0, link 0 (-1), link 0 1,
      link (-1) (-1), link (-1) 1, link 1 (-1), link 1 1]
  have hb := (square_cap (h x)).2
  linarith only [hu,hb]

private theorem psi_projection (p q : Point → Cell ℝ) (x : Point) :
    (psiSq (q x)+chiSq (q x))*psiSq (q x) +
      (2/361)*area (q x)*bondLoad (area ∘ q) x =
      256*(2*psiSq (q x)-psiDot (q x) (p x)-psiDot (q x) (nextSheet p q x)) := by
  simp only [psiSq, chiSq, psiDot, nextSheet, advanceLoaded, area]
  ring

private theorem chi_projection (p q : Point → Cell ℝ) (x : Point) :
    (psiSq (q x)+well (chiSq (q x)))*chiSq (q x) +
      (2/361)*area (q x)*bondLoad (area ∘ q) x +
      2*((q x).clock*bondLoad (Cell.clock ∘ q) x +
        (q x).signal*bondLoad (Cell.signal ∘ q) x) =
      256*(2*chiSq (q x)-chiDot (q x) (p x)-chiDot (q x) (nextSheet p q x)) := by
  simp only [psiSq, chiSq, chiDot, nextSheet, advanceLoaded, well, area]
  ring

private theorem well_dominates {s : ℝ} (hs : 5000 ≤ s) : s ≤ well s := by
  have hd : (1000:ℝ) ≤ s-361 := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hd 4
  have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ s-361 by linarith)
  unfold well
  rw [pow_succ]
  linarith only [h, hs]

private theorem square_floor {M r : ℝ} (hM : 10000 ≤ M) (hr : M/2 ≤ r) :
    M^2/4 ≤ r^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+M/2 by linarith)]

/-- A field density above half of any proposed cap of at least 10000
forces an overshoot in the very next exact V3.7 layer. -/
theorem exceeds_cap (p q : Point → Cell ℝ) (x : Point) {M : ℝ} (hM : 10000 ≤ M)
    (old : size (p x) ≤ M) (now : ∀ y, size (q y) ≤ M)
    (hit : M/2 < size (q x)) : M < size (nextSheet p q x) := by
  by_contra! hf
  have ha := area_floor q x (show 0 ≤ M by linarith) now
  have hb := square_cap (now x)
  have ho := square_cap old
  have hn := square_cap hf
  have hm : 10000*M ≤ M^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-10000 by linarith)]
  rcases lt_max_iff.mp hit with hp | hc
  · have pr := psi_projection p q x
    have hf₀ : -M ≤ psiDot (q x) (p x) := by
      simp only [psiDot]
      unfold psiSq at hb ho
      nlinarith only [hb.1, ho.1, sq_nonneg ((q x).matter+(p x).matter),
        sq_nonneg ((q x).matterSide+(p x).matterSide)]
    have hf₁ : -M ≤ psiDot (q x) (nextSheet p q x) := by
      simp only [psiDot]
      unfold psiSq at hb hn
      nlinarith only [hb.1, hn.1, sq_nonneg ((q x).matter+(nextSheet p q x).matter),
        sq_nonneg ((q x).matterSide+(nextSheet p q x).matterSide)]
    have hpos : 0 ≤ chiSq (q x)*psiSq (q x) := mul_nonneg (chi_nonneg _) (psi_nonneg _)
    nlinarith only [pr, ha, hf₀, hf₁, hb.1, hpos, square_floor hM hp.le, hm, hM]
  · have pr := chi_projection p q x
    have hs := spring_floor q x now
    have hr : 5000 ≤ chiSq (q x) := by linarith
    have hf₀ : -M ≤ chiDot (q x) (p x) := by
      simp only [chiDot]
      unfold chiSq at hb ho
      nlinarith only [hb.2, ho.2, sq_nonneg ((q x).clock+(p x).clock),
        sq_nonneg ((q x).signal+(p x).signal)]
    have hf₁ : -M ≤ chiDot (q x) (nextSheet p q x) := by
      simp only [chiDot]
      unfold chiSq at hb hn
      nlinarith only [hb.2, hn.2, sq_nonneg ((q x).clock+(nextSheet p q x).clock),
        sq_nonneg ((q x).signal+(nextSheet p q x).signal)]
    have hpos : 0 ≤ psiSq (q x)*chiSq (q x) := mul_nonneg (psi_nonneg _) (chi_nonneg _)
    have hw := mul_le_mul_of_nonneg_right (well_dominates hr) (show 0 ≤ chiSq (q x) by linarith)
    nlinarith only [pr, ha, hf₀, hf₁, hb.2, hpos, square_floor hM hc.le, hm, hM, hs, hc, hw]

private theorem initial_bounded (g : Port → Bool) (x : Point) :
    size (history g 0 x : Cell ℝ) ≤ 361 := by
  change size (seed g false x : Cell ℝ) ≤ 361
  unfold seed
  cases wallAt g (![x.1,0,x.2] : CubicSite) <;> by_cases h : x.2 = 1 <;>
    norm_num [launchLayer, size, psiSq, chiSq, h]

/-- The exact live history is unbounded in joint density over sites and
layers once the recorded high-amplitude seed has occurred. -/
theorem no_uniform_cap (g : Port → Bool)
    (seedHit : ∃ n x, (10000:ℝ) ≤ size (history g n x : Cell ℝ)) :
    ¬ ∃ B : ℝ, ∀ n x, size (history g n x : Cell ℝ) ≤ B := by
  rintro ⟨B,hB⟩
  let S : Set ℝ := {r | ∃ n : ℕ, ∃ x : Point, r = size (history g n x : Cell ℝ)}
  have hb : BddAbove S := ⟨B, by rintro r ⟨n,x,rfl⟩; exact hB n x⟩
  have hcap (n : ℕ) (x : Point) : size (history g n x : Cell ℝ) ≤ sSup S :=
    le_csSup hb ⟨n,x,rfl⟩
  obtain ⟨n,x,h⟩ := seedHit
  have hM : (10000:ℝ) ≤ sSup S := h.trans (hcap n x)
  obtain ⟨r, hr, hv⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_, n, x, rfl⟩)
    (show sSup S/2 < sSup S by linarith)
  obtain ⟨m,y,rfl⟩ := hr
  cases m with
  | zero => linarith [initial_bounded g y]
  | succ t =>
    have hgt := exceeds_cap (history g t) (history g (t+1)) y hM (hcap t y) (hcap (t+1)) hv
    exact (not_lt_of_ge (hcap (t+2) y)) hgt

private theorem high_clock_size (a : Cell ℝ) (h : (10^32 : ℝ) < a.clock) :
    (10000:ℝ) ≤ size a := by
  have ht : (100:ℝ) < a.clock := by linarith
  apply le_trans _ (le_max_right _ _)
  unfold chiSq
  nlinarith only [sq_nonneg a.signal,
    mul_nonneg (show 0 ≤ a.clock-100 by linarith) (show 0 ≤ a.clock+100 by linarith)]

section
attribute [local irreducible] LiveSlits.encounter SlitSheet.history

private theorem seed_from_clock (g : Port → Bool) (n : ℕ) (x : CubicSite)
    (h : (10^32 : ℝ) < ((encounter g n).chi x 0).re) :
    (10000:ℝ) ≤ size (history g n (view x) : Cell ℝ) := by
  have he : ((encounter g n).chi x 0).re = (history g n (view x) : Cell ℝ).clock := by
    rw [← history_is_native]
    simp [embed]
  apply high_clock_size
  exact he ▸ h

theorem same_live_history_unbounded (g : Port → Bool) :
    ¬ ∃ B : ℝ, ∀ n x, size (history g n x : Cell ℝ) ≤ B := by
  apply no_uniform_cap g
  let x : CubicSite := ![30,0,1]
  have hz : x 2 = 1 := rfl
  have hl : (17 : ℤ) < |x 0-Port.center .left| := by
    change (17:ℤ) < |30-(-12)|
    norm_num
  have hr : (17 : ℤ) < |x 0-Port.center .right| := by
    change (17:ℤ) < |30-12|
    norm_num
  exact ⟨12, view x, seed_from_clock g 12 x (SlitScreenGate.lit_wall_escape g x hz hl hr)⟩

end

private theorem solid_dark_seed (t : Bool) :
    planar (fun z => widen (SlitWallCertificate.preparedSolid (1/16) false t z)) =
      withoutLaunch (planar (launchLayer true t)) := by
  unfold planar withoutLaunch
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x
    by_cases hz : x 2 = 1 <;> cases t <;>
      norm_num [SlitWallCertificate.preparedSolid, widen, launchLayer, hz]
  · funext x
    by_cases hz : x 2 = 1 <;>
      norm_num [SlitWallCertificate.preparedSolid, widen, launchLayer, hz]

private theorem dark_solid_history (n : ℕ) :
    evolve (1/16) (withoutLaunch (planar (launchLayer true false)))
      (withoutLaunch (planar (launchLayer true true))) n =
    planar (fun z => widen (SlitWallCertificate.solidHistory (1/16) false n z)) := by
  induction n using Nat.twoStepInduction with
  | zero => exact (solid_dark_seed false).symm
  | one => exact (solid_dark_seed true).symm
  | more n h₀ h₁ =>
    rw [evolve, h₀, h₁, native_step]
    congr 1
    funext z
    change advanceCell (1/16) _ _ _ _ = widen
      (advanceCell (1/16) (SlitWallCertificate.solidHistory (1/16) false n z)
        (SlitWallCertificate.solidHistory (1/16) false (n+1) (z-1))
        (SlitWallCertificate.solidHistory (1/16) false (n+1) z)
        (SlitWallCertificate.solidHistory (1/16) false (n+1) (z+1)))
    have h := advance_widen (1/16) (SlitWallCertificate.solidHistory (1/16) false n z)
      (SlitWallCertificate.solidHistory (1/16) false (n+1) (z-1))
      (SlitWallCertificate.solidHistory (1/16) false (n+1) z)
      (SlitWallCertificate.solidHistory (1/16) false (n+1) (z+1))
    have hh : ((1/16 : ℚ) : ℝ) = (1/16 : ℝ) := by norm_num
    rw [hh] at h
    exact h.symm

/-- The dark control retains the same wall state. A solid patch still
reaches the certified large radial value with the area term identically
zero by LiveSlits.unlit_area_zero. -/
theorem same_wall_dark_escape (g : Port → Bool) (x : CubicSite) (hz : x 2 = 1)
    (hl : (17:ℤ) < |x 0-Port.center .left|) (hr : (17:ℤ) < |x 0-Port.center .right|) :
    (10^32 : ℝ) < ((evolve (1/16) (withoutLaunch (initial g false))
      (withoutLaunch (initial g true)) 12).chi x 0).re := by
  have agree (t : Bool) :
      Causality.sameBox x 12 (withoutLaunch (initial g t))
        (withoutLaunch (planar (launchLayer true t))) := by
    intro u hu
    obtain ⟨hp,hc⟩ := SlitScreenGate.solid_patch_initial g t x 12 hl hr u hu
    exact ⟨hp, by simp only [withoutLaunch, hc]⟩
  have hc := (Causality.causal_box (1/16) _ _ _ _ 12 x (agree false) (agree true)).2
  rw [dark_solid_history] at hc
  have he := congrArg Complex.re (congrFun hc 0)
  have hv : ((evolve (1/16) (withoutLaunch (initial g false))
      (withoutLaunch (initial g true)) 12).chi x 0).re =
      ((SlitWallCertificate.solidHistory (1/16) false 12 1).clock : ℝ) := by
    simpa [planar,widen,hz] using he
  rw [hv]
  exact_mod_cast (SlitWallCertificate.solid_wall_escape false)

end
end YoungInterference.SlitRunaway
