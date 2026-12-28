/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitLateArrival

/-! # Force attribution of the late live-slit response -/

namespace YoungInterference.SlitLateForces

open LiveSlits SlitPlanar SlitSheet SlitDirectional SlitRetardedSource SlitLateArrival SlitScreenTransfer
open Stage1Native.SharedAction

noncomputable section

def wellForce (q : Point → Cell ℝ) (x : Point) : ℝ :=
  3*((q x).clock^2+(q x).signal^2-361)^5/19^8 * (q x).signal

def matterForce (q : Point → Cell ℝ) (x : Point) : ℝ :=
  ((q x).matter^2+(q x).matterSide^2)*(q x).signal

def areaForce (q : Point → Cell ℝ) (x : Point) : ℝ :=
  -(2*(q x).matter*bondLoad (area ∘ q) x/361)

theorem force_identity (q : Point → Cell ℝ) (x : Point) :
    transverseLoad q x = wellForce q x + matterForce q x + areaForce q x := by
  simp only [transverseLoad, wellForce, matterForce, areaForce]
  ring

/-- Read the late part of a force difference off the exact lit histories. -/
def lateForce (f : (Point → Cell ℝ) → Point → ℝ) (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  if n ≤ 4 then 0 else f (history g (n+1)) x-f (history sealed (n+1)) x

theorem late_drive_identity (g : Port → Bool) :
    late g = fun n x => lateForce wellForce g n x +
      lateForce matterForce g n x + lateForce areaForce g n x := by
  funext n x
  by_cases h : n ≤ 4
  · simp [late, lateForce, h]
  · simp only [late, lateForce, drive, h, ite_false, force_identity]
    ring

theorem exact_late_force_response (g : Port → Bool) (n : ℕ) (x : Point) :
    retarded (late g) n x =
      retarded (lateForce wellForce g) n x + retarded (lateForce matterForce g) n x +
        retarded (lateForce areaForce g) n x := by
  conv_lhs => rw [late_drive_identity]
  rw [add_sources, add_sources]

/-- The readout after removing the propagated late area response.
The material trajectory is still the unchanged live trajectory. -/
def withoutLateArea (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  retarded (early g) n x + retarded (lateForce wellForce g) n x +
    retarded (lateForce matterForce g) n x

theorem area_removed_identity (g : Port → Bool) (n : ℕ) (x : Point) :
    excessSignal g n x =
      withoutLateArea g n x + retarded (lateForce areaForce g) n x := by
  rw [split_arrival, exact_late_force_response]
  unfold withoutLateArea
  ring

private theorem sourceRecord_add (f g : ℕ → Point → ℝ) (x : CubicSite) (times : Finset ℕ)
    (ω gain : ℝ) :
    sourceRecord (fun n y => f n y+g n y) x times ω gain =
      sourceRecord f x times ω gain + sourceRecord g x times ω gain := by
  simp only [sourceRecord, add_sources, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

/-- A precise observable test for whether removing the late reciprocal
area force is enough. The late well and matter responses remain. -/
theorem exact_screen_forces (g : Port → Bool) (x : CubicSite) (times : Finset ℕ)
    (ω gain : ℝ) :
    screenRecord g x times ω gain =
      sourceRecord (early g) x times ω gain +
      sourceRecord (lateForce wellForce g) x times ω gain +
      sourceRecord (lateForce matterForce g) x times ω gain +
      sourceRecord (lateForce areaForce g) x times ω gain := by
  rw [exact_screen_split, late_drive_identity, sourceRecord_add, sourceRecord_add]
  ring

def reflect (x : Point) : Point := (-x.1,x.2)

private theorem reflect_move (x : Point) (a b : ℤ) :
    reflect (move x a b) = move (reflect x) (-a) b := by
  apply Prod.ext
  · dsimp [reflect, move]
    ring
  · rfl

private theorem mirror_load (f : Point → ℝ) (x : Point) :
    bondLoad (f ∘ reflect) x = bondLoad f (reflect x) := by
  simp only [bondLoad, Function.comp_apply, reflect_move, neg_neg, neg_zero]
  ring

private theorem mirror_step (p q : Point → Cell ℝ) (x : Point) :
    nextSheet (p ∘ reflect) (q ∘ reflect) x = nextSheet p q (reflect x) := by
  change advanceLoaded (1/16) (p (reflect x)) (q (reflect x))
    (bondLoad ((area ∘ q) ∘ reflect) x)
    (bondLoad ((Cell.clock ∘ q) ∘ reflect) x)
    (bondLoad ((Cell.signal ∘ q) ∘ reflect) x) = _
  simp only [nextSheet, mirror_load]

private theorem mirror_wall (g : Port → Bool) (h : g .left = g .right) (x : Point) :
    wallAt g ![(-x.1),0,x.2] = wallAt g ![x.1,0,x.2] := by
  change
    Bool.not ((g .left && decide (|(-x.1)-(-12:ℤ)| ≤ 5)) ||
      (g .right && decide (|(-x.1)-12| ≤ 5))) =
    Bool.not ((g .left && decide (|x.1-(-12:ℤ)| ≤ 5)) ||
      (g .right && decide (|x.1-12| ≤ 5)))
  have hl : decide (|(-x.1)-(-12:ℤ)| ≤ 5) = decide (|x.1-12| ≤ 5) := by
    apply congrArg (fun a : ℤ => decide (a ≤ 5))
    rw [show (-x.1)-(-12:ℤ) = -(x.1-12) by ring, abs_neg]
  have hr : decide (|(-x.1)-12| ≤ 5) = decide (|x.1-(-12)| ≤ 5) := by
    apply congrArg (fun a : ℤ => decide (a ≤ 5))
    rw [show (-x.1)-12 = -(x.1-(-12)) by ring, abs_neg]
  simp only [h, hl, hr, Bool.or_comm]

theorem mirror_history (g : Port → Bool) (h : g .left = g .right) (n : ℕ) (x : Point) :
    (history g n (reflect x) : Cell ℝ) = history g n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [history, seed, reflect, mirror_wall g h]
  | one => simp [history, seed, reflect, mirror_wall g h]
  | more n h₀ h₁ =>
    change nextSheet (history g n) (history g (n+1)) (reflect x) =
      nextSheet (history g n) (history g (n+1)) x
    rw [← mirror_step, show history g n ∘ reflect = history g n from funext h₀,
      show history g (n+1) ∘ reflect = history g (n+1) from funext h₁]

/-- Mirroring a detector preserves the full matched signal. An odd
mirror subtraction erases the original fringe and the noise together. -/
theorem mirrored_screen (i y z : ℤ) (times : Finset ℕ) (ω gain : ℝ) :
    screenRecord both ![(-i),y,z] times ω gain = screenRecord both ![i,y,z] times ω gain := by
  unfold screenRecord
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have h (g : Port → Bool) (hg : g .left = g .right) :
      reading g n ![(-i),y,z] = reading g n ![i,y,z] := by
    simp only [reading_is_sheet]
    exact congrArg Cell.signal (mirror_history g hg n (i,z))
  simp only [excess, h both rfl, h sealed rfl]

theorem odd_screen_zero (i y z : ℤ) (times : Finset ℕ) (ω gain : ℝ) :
    screenRecord both ![i,y,z] times ω gain -
      screenRecord both ![(-i),y,z] times ω gain = 0 := by
  rw [mirrored_screen, sub_self]

theorem perpendicular_channel_zero (g : Port → Bool) (n : ℕ) (x : CubicSite) :
    (encounter g n).chi x 2 = 0 := by
  rw [← history_is_native]
  simp [embed]

/-- A static linear analyzer of the two transverse components can only
rescale the full original optical reading for this preparation. -/
theorem transverse_analyzer (g : Port → Bool) (n : ℕ) (x : CubicSite) (a b : ℝ) :
    a*((encounter g n).chi x 1).re + b*((encounter g n).chi x 2).re =
      a*reading g n x := by
  simp [reading, perpendicular_channel_zero]

end
end YoungInterference.SlitLateForces
