/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitScreenTransfer
import LeanYoungInterferenceDerivation.SlitWallCertificate

/-! # A stability and arrival conflict for the original slit preparation -/

namespace YoungInterference.SlitScreenGate

open LiveSlits SlitPlanar SlitDirectional SlitScreenTransfer SlitWallCertificate
open LeanEinstein.V37Substrate (c19Coord)
open Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics

/-- A site whose initial dependency box misses both openings has the same
initial layers there as the uncut planar wall. -/
theorem solid_patch_initial (g : Port → Bool) (t : Bool) (x : CubicSite) (n : ℕ)
    (hl : (5:ℤ)+(n:ℤ) < |x 0-Port.center .left|)
    (hr : (5:ℤ)+(n:ℤ) < |x 0-Port.center .right|) :
    Causality.sameBox x n (initial g t) (planar (launchLayer true t)) := by
  intro u hu
  have hd := hu 0
  have far (s : Port) (hs : (5:ℤ)+(n:ℤ) < |x 0-s.center|) :
      ¬|u 0-s.center| ≤ 5 := by
    intro he
    have hh := abs_add_le (x 0-u 0) (u 0-s.center)
    rw [show x 0-u 0+(u 0-s.center) = x 0-s.center by ring, abs_sub_comm (x 0) (u 0)] at hh
    omega
  have hw : wallAt g u = true := by simp [wallAt, far .left hl, far .right hr]
  constructor <;> simp [initial, planar, hw, launchLayer]

/-- The same two-slit history contains an exactly planar solid patch
where the material preparation lies outside the causal reach of both cuts. -/
theorem lit_wall_escape (g : Port → Bool) (x : CubicSite) (hz : x 2 = 1)
    (hl : (17 : ℤ) < |x 0-Port.center .left|)
    (hr : (17 : ℤ) < |x 0-Port.center .right|) :
    (10^32 : ℝ) < ((encounter g 12).chi x 0).re := by
  have agree (t : Bool) := solid_patch_initial g t x 12 hl hr
  have hh := (Causality.causal_box (1/16) _ _ _ _ 12 x (agree false) (agree true)).2
  have hclock : ((encounter g 12).chi x 0).re = (pulseHistory true 12 1 : Cell ℝ).clock := by
    rw [native_history] at hh
    have he := congrArg Complex.re (congrFun hh 0)
    simpa [encounter, planar, hz] using he
  have hsolid : solidHistory (1/16) true = pulseHistory true := by
    unfold solidHistory pulseHistory
    rw [funext (original_solid_data false), funext (original_solid_data true)]
  have hc := congrArg Cell.clock (history_widen true 12 1)
  rw [hclock, ← hc]
  change (10^32 : ℝ) < ((pulseHistory true 12 1 : Cell ℚ).clock : ℝ)
  have hb := solid_wall_escape true
  rw [hsolid] at hb
  exact_mod_cast hb

/-- A downstream site cannot register a difference between open and
sealed shots while its past box avoids the depth-one material plane. -/
theorem before_wall_arrival (g : Port → Bool) (n : ℕ) (x : CubicSite)
    (hz : 1+(n:ℤ) < x 2) : excess g n x = 0 := by
  have agree (t : Bool) : Causality.sameBox x n (initial g t) (initial sealed t) := by
    intro u hu
    have hne : u 2 ≠ 1 := by
      have h := (abs_le.mp (hu 2)).1
      omega
    constructor <;> simp [initial, launchLayer, hne]
  have hc := (Causality.causal_box (1/16) _ _ _ _ n x (agree false) (agree true)).2
  have hreading : reading g n x = reading sealed n x :=
    congrArg Complex.re (congrFun hc 1)
  exact sub_eq_zero.mpr hreading

/-- Time gating through the certified escape layer leaves every opening
control dark in the background-subtracted record at depths beyond 13. -/
theorem early_screen_is_silent (g : Port → Bool) (x : CubicSite) (times : Finset ℕ)
    (omega normalization : ℝ) (hwindow : ∀ n ∈ times, n ≤ 12) (hz : 13 < x 2) :
    screenRecord g x times omega normalization = 0 := by
  unfold screenRecord
  rw [show (∑ n ∈ times, Window.phaseWeight omega (1/16) n * (excess g n x : ℂ)) = 0 by
    apply Finset.sum_eq_zero
    intro n hn
    have ht := hwindow n hn
    rw [before_wall_arrival g n x (by omega), Complex.ofReal_zero, mul_zero], mul_zero]


/-- Discard sites behind a moving computational boundary. Measurements in
front of it still use the full V3.7 stencil and the original initial data. -/
private noncomputable def crop (lag : ℤ) (n : ℕ) (q : Field) : Field :=
  ⟨fun x => if (n:ℤ)-lag ≤ x 2 then q.psi x else 0,
   fun x => if (n:ℤ)-lag ≤ x 2 then q.chi x else 0⟩

noncomputable def leadingHistory (g : Port → Bool) (lag : ℤ) : ℕ → Field
  | 0 => initial g false
  | 1 => initial g true
  | n+2 => crop lag (n+2)
      (next (1/16) (leadingHistory g lag n) (leadingHistory g lag (n+1)))

/-- Moving the retained region forward by one depth per layer preserves
both actual fields there. The update has no incoming dependency through
the discarded boundary. -/
theorem leading_region_exact (g : Port → Bool) (lag : ℤ) (n : ℕ) (x : CubicSite)
    (hf : (n:ℤ)-lag ≤ x 2) : Causality.sameSite x (leadingHistory g lag n) (encounter g n) := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | one => exact ⟨rfl, rfl⟩
  | more n h₀ h₁ =>
    have hp := h₀ x (by omega)
    have hq := h₁ x (by omega)
    have hn (v) : Causality.sameSite (infiniteGeometry.neighbor x v)
        (leadingHistory g lag (n+1)) (encounter g (n+1)) := by
      apply h₁
      change (n:ℤ)+1-lag ≤ x 2 + c19Coord 2 v
      have hb : -1 ≤ c19Coord 2 v := by fin_cases v <;> decide
      omega
    have he := Causality.next_local (1/16) x _ _ _ _ hp hq hn
    have ht : encounter g (n+2) = next (1/16) (encounter g n) (encounter g (n+1)) := rfl
    rw [leadingHistory, ht]
    unfold Causality.sameSite at he ⊢
    simpa only [crop, hf, ite_true] using he

/-- The time window may travel with the leading signal. These samples
remain samples of the original encounter at arbitrarily large depths. -/
theorem leading_screen_sample (g : Port → Bool) (lag : ℤ) (n : ℕ) (x : CubicSite)
    (hf : (n:ℤ)-lag ≤ x 2) :
    ((leadingHistory g lag n).chi x 1).re = reading g n x :=
  congrArg Complex.re (congrFun (leading_region_exact g lag n x hf).2 1)


/-- A fixed leading-layer delay cannot retain a detector at the continuum
long-wave arrival schedule once its depth is large enough. Here the
original step is 1/16 and the candidate continuum speed is √12. -/
theorem leading_window_misses_long_wave (lag : ℤ) (n : ℕ) (z : ℤ)
    (hz : 0 < z) (hd : lag ≤ 3*z) (harrival : 16*(z:ℝ) ≤ Real.sqrt 12*(n:ℝ)) :
    z < (n:ℤ)-lag := by
  have hs : Real.sqrt (12:ℝ) < 4 := by
    have hsq := Real.sq_sqrt (show 0 ≤ (12:ℝ) by norm_num)
    nlinarith [Real.sqrt_nonneg (12:ℝ)]
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hp : 0 < (z:ℝ) := by exact_mod_cast hz
    have he := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (12:ℝ)) h
    linarith
  have hh := mul_lt_mul_of_pos_right hs hn
  have hfast : 4*(z:ℝ) < (n:ℝ) := by linarith
  have hi : 4*z < (n:ℤ) := by exact_mod_cast hfast
  omega

end YoungInterference.SlitScreenGate
