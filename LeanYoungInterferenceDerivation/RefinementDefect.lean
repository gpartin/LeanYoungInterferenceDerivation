/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.FrozenWallReference
import LeanYoungInterferenceDerivation.ExteriorStability

/-! # Fixed-scale bounds on the exact live-to-frozen receiver defect -/
namespace YoungInterference.RefinementDefect

open ExteriorScreen ExteriorStability FrozenWallReference SlitPlanar SlitSheet Filter
open scoped Topology

noncomputable section

private theorem held_layer_wrap (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x)
    (f : Layer) (hf : ∀ x, f (FixedScaleWall.wrap s x) = f x) (x : Point) :
    heldLayer s c f (FixedScaleWall.wrap s x) = heldLayer s c f x := by
  simp [heldLayer, FixedScaleWall.matter_periodic, hc x, hf x]

theorem frozen_signal_wrap (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) (n : ℕ) :
    ∀ x, frozenSignal s c n (FixedScaleWall.wrap s x) = frozenSignal s c n x := by
  induction n using Nat.twoStepInduction with
  | zero => intro x; exact congrArg Cell.signal (native_flight_wrap s c hc 0 x)
  | one => intro x; exact congrArg Cell.signal (native_flight_wrap s c hc 1 x)
  | more j h₀ h₁ =>
    intro x
    simp only [frozenSignal]
    exact congrArg Cell.signal (tile_step_wrap s _ _
      (held_layer_wrap s c hc _ h₀) (held_layer_wrap s c hc _ h₁) x)

private theorem boundary_wrap (s : FixedScaleWall.Factor) (f : Layer)
    (hf : ∀ x, f (FixedScaleWall.wrap s x) = f x) (x : Point) :
    boundary (depthMask s 71) f (FixedScaleWall.wrap s x) =
      boundary (depthMask s 71) f x := by
  have hm (z : Point) : depthMask s 71 (FixedScaleWall.wrap s z) = depthMask s 71 z := by
    simp only [depthMask, FixedScaleWall.wrap_idempotent]
  have hr (z : Point) : restricted (depthMask s 71) f (FixedScaleWall.wrap s z) =
      restricted (depthMask s 71) f z := by rw [restricted, hm, hf]; rfl
  simp only [boundary, hm, bond_wrap s f hf, bond_wrap s _ hr]

private theorem native_sources_wrap (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) (j : ℕ) (x : Point) :
    sources (depthMask s 71) s c j (FixedScaleWall.wrap s x) = sources (depthMask s 71) s c j x := by
  have hl := native_flight_wrap s c hc (j+1)
  have hs (z : Point) : signal s c (j+1) (FixedScaleWall.wrap s z) = signal s c (j+1) z :=
    congrArg Cell.signal (hl z)
  have ha := bond_wrap s (area ∘ liveLayer s c (j+1)) (fun z => congrArg area (hl z)) x
  simp only [sources, Pi.add_apply, interfaceSource, matterSource, wellSource, areaSource,
    boundary_wrap s _ hs, restricted, depthMask, FixedScaleWall.wrap_idempotent,
    matterLoad, wellLoad, areaLoad, hl x, ha]

private theorem frozen_sources_wrap (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) (j : ℕ) (x : Point) :
    frozenSources (depthMask s 71) s c j (FixedScaleWall.wrap s x) =
      frozenSources (depthMask s 71) s c j x := by
  have hf := frozen_signal_wrap s c hc (j+1)
  have hl : frozenLayer s c (j+1) (FixedScaleWall.wrap s x) = frozenLayer s c (j+1) x :=
    held_layer_wrap s c hc _ hf x
  rw [frozen_sources_exterior]
  simp only [Pi.add_apply, boundary_wrap s _ hf, restricted, depthMask,
    FixedScaleWall.wrap_idempotent, wellLoad, hl]

def sourceDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  sources (depthMask s 71) s c-frozenSources (depthMask s 71) s c

def tileDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) (j : ℕ) (x : Tile s) : ℂ :=
  sourceDefect s c j (tileRepresentative s x)

theorem tile_defect_is_native (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    tileSource s 71 (tileDefect s c) = sourceDefect s c := by
  funext j x
  simp only [tileSource, tileDefect, sourceDefect, Pi.sub_apply, tile_representative_wrap,
    native_sources_wrap s c hc, frozen_sources_wrap s c hc]
  by_cases hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2
  · simp [depthMask, hx]
  · simp [sources, interfaceSource, matterSource, wellSource, areaSource,
      frozenSources, boundary, restricted, depthMask, hx]

def accumulatedDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (7015*(s : ℕ)), tileL2 s (tileDefect s c j)

/-- The exact live-to-frozen difference is bounded at the original
raw screen by a genuine exterior source norm. The gain is independent
of refinement, and the source uses the full two-field live step. -/
theorem raw_difference_le_accumulated_defect (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ)
    (hc : ∀ x, c (FixedScaleWall.wrap s x) = c x) :
    ‖rawScreen s c y-frozenScreen s c y‖ ≤ receiverWorkConstant*accumulatedDefect s c := by
  rw [raw_screen_eq_frozen_add_defect, add_sub_cancel_left]
  have h := raw_drive_accumulated_l2 s y (tileDefect s c)
  rw [tile_defect_is_native s c hc] at h
  exact h

theorem raw_difference_vanishes_of_accumulated_defect (s : ℕ → FixedScaleWall.Factor)
    (c : ℕ → Point → ℝ) (y : ℤ)
    (hc : ∀ n x, c n (FixedScaleWall.wrap (s n) x) = c n x)
    (hd : Tendsto (fun n => accumulatedDefect (s n) (c n)) atTop (𝓝 0)) :
    Tendsto (fun n => rawScreen (s n) (c n) y-frozenScreen (s n) (c n) y) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => raw_difference_le_accumulated_defect (s n) (c n) y (hc n))
  simpa only [mul_zero] using hd.const_mul receiverWorkConstant

def primitive {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) : V :=
  ∑ j ∈ Finset.range n, f j

private theorem primitive_succ {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    primitive f (n+1) = primitive f n+f n := Finset.sum_range_succ f n

theorem response_as_primitive_difference (mask : Layer) (f : Source) (n : ℕ) :
    response mask f n = response mask (primitive f) (n+1)-response mask (primitive f) n := by
  let A := shift mask
  let g : ℕ → Phase := fun j => kick (primitive f j)
  have hzero : g 0 = 0 := by simp [g, primitive, kick]
  have hshift (j : ℕ) : causalSum A (fun i => g (i+1)) j = causalSum A g (j+1) := by
    induction j with
    | zero => simp [causalSum, hzero]
    | succ j ih =>
      rw [causalSum_succ A (fun i => g (i+1)) j, ih, ← causalSum_succ A g (j+1)]
  have hd : (fun j => kick (f j)) = fun j => g (j+1)-g j := by
    funext j
    simp [g, primitive_succ, kick, smul_add]
  change (causalSum A (fun j => kick (f j)) n).2 =
    (causalSum A g (n+1)).2-(causalSum A g n).2
  rw [hd, ← hshift n]
  simp only [causalSum, map_sub, Finset.sum_sub_distrib, Prod.snd_sub]

private theorem sum_time_difference (w u : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, w j*(u (j+1)-u j)) =
      (∑ j ∈ Finset.range N, (w j-w (j+1))*u (j+1))+w N*u N-w 0*u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

def screenedWeight (s : FixedScaleWall.Factor) (y : ℤ) (n : ℕ) (x : Point) : ℂ :=
  if n ≤ 7015*(s : ℕ) then detectorWeight s y (n,x) else 0

def receiverDifference (s : FixedScaleWall.Factor) (y : ℤ) (n : ℕ) (x : Point) : ℂ :=
  screenedWeight s y n x-screenedWeight s y (n+1) x

/-- Temporal summation by parts is exact for the original receiver,
including its terminal readout. Oscillating forces enter through their
signed time integrals and the difference of consecutive receiver weights. -/
theorem drive_as_tested_primitive (s : FixedScaleWall.Factor) (y : ℤ) (mask : Layer) (f : Source) :
    driveRecord s y mask f =
      ∑ j ∈ Finset.range (7015*(s : ℕ)+1), ∑ x ∈ detectorSites s y,
        receiverDifference s y j x*response mask (primitive f) (j+1) x := by
  let N := 7015*(s : ℕ)
  unfold driveRecord FixedScaleScreen.referenceRecord detectorEvents
  change (∑ e ∈ (Finset.range (N+1)) ×ˢ detectorSites s y,
    detectorWeight s y e*response mask f e.1 e.2) = _
  rw [Finset.sum_product, Finset.sum_comm, Finset.sum_comm (s := Finset.range (N+1))]
  apply Finset.sum_congr rfl
  intro x _
  let w := fun j => screenedWeight s y j x
  let u := fun j => response mask (primitive f) j x
  have hW : w (N+1) = 0 := by simp [w, screenedWeight, N]
  have hu : u 0 = 0 := by simp [u, response, causalSum]
  have he := sum_time_difference w u (N+1)
  rw [hW, zero_mul, add_zero, hu, mul_zero, sub_zero] at he
  refine (Finset.sum_congr rfl (fun j hj => ?_)).trans he
  have hj' : j ≤ 7015*(s : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [response_as_primitive_difference mask f j]
  simp only [w, u, screenedWeight, ite_eq_left hj', Pi.sub_apply]

theorem raw_difference_as_tested_primitive (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    rawScreen s c y-frozenScreen s c y =
      ∑ j ∈ Finset.range (7015*(s : ℕ)+1), ∑ x ∈ detectorSites s y,
        receiverDifference s y j x*response (depthMask s 71)
          (primitive (sourceDefect s c)) (j+1) x := by
  rw [raw_screen_eq_frozen_add_defect, add_sub_cancel_left]
  exact drive_as_tested_primitive s y (depthMask s 71) (sourceDefect s c)

end
end YoungInterference.RefinementDefect
