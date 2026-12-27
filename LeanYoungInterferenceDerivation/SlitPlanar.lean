/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.Causality

/-! # Fully live real matter and χ for a locally planar encounter -/

namespace YoungInterference.SlitPlanar

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics
open scoped BigOperators ComplexConjugate

/-- Axial and transverse components of both native fields, stored together
for the invariant real plane. -/
structure Cell (K : Type) where
  matter : K
  matterSide : K
  clock : K
  signal : K

section Arithmetic
variable {K : Type} [Field K]

def area (q : Cell K) : K := q.clock*q.matterSide-q.signal*q.matter

def spring (a b c : K) : K := 6*(2*b-a-c)

def advanceLoaded (h : K) (old now : Cell K) (g clockLoad signalLoad : K) : Cell K :=
  let p := now.matter
  let b := now.matterSide
  let c := now.clock
  let v := now.signal
  let m := p^2+b^2
  let r := c^2+v^2
  let k := m+3*(r-361)^5/19^8
  let σ := m+r
  ⟨2*p-old.matter-h^2*(σ*p-2*v*g/361),
    2*b-old.matterSide-h^2*(σ*b+2*c*g/361),
    2*c-old.clock-h^2*(k*c+2*clockLoad+2*b*g/361),
    2*v-old.signal-h^2*(k*v+2*signalLoad-2*p*g/361)⟩

/-- Centered step on a profile along one Cartesian axis. The coefficient of
the planar spring is identified from the 18 exact neighbors below. -/
def advanceCell (h : K) (old left now right : Cell K) : Cell K :=
  advanceLoaded h old now (spring (area left) (area now) (area right))
    (spring left.clock now.clock right.clock) (spring left.signal now.signal right.signal)

def exactHistory (h : K) (old now : ℤ → Cell K) : ℕ → ℤ → Cell K
  | 0 => old
  | 1 => now
  | n+2 => fun z => advanceCell h (exactHistory h old now n z)
    (exactHistory h old now (n+1) (z-1)) (exactHistory h old now (n+1) z)
    (exactHistory h old now (n+1) (z+1))

/-- A single transverse input at depth zero on layer one. The wall is a
prepared axial matter density at depth one on the first two layers. -/
def launchLayer (wall now : Bool) (z : ℤ) : Cell K :=
  ⟨if wall && z == 1 then (if now then 22 else 11) else 0, 0,
    if wall && z == 1 then 15 else 19, if now && z == 0 then 1 else 0⟩

/-- Common material and incident data for the open and solid comparisons. -/
def pulseHistory (wall : Bool) (n : ℕ) (z : ℤ) : Cell K :=
  exactHistory (1/16) (launchLayer wall false) (launchLayer wall true) n z

end Arithmetic

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
/-- Short rational certificates check the detector one and two sites past
the wall. Bounds are deliberately wider than the exact rational readings. -/
theorem rational_transmission :
    (12/1000 : ℚ) < (pulseHistory false 4 2).signal ∧
    0 < (pulseHistory true 4 2 : Cell ℚ).signal ∧
    (pulseHistory true 4 2 : Cell ℚ).signal < 6/1000 ∧
    (78/100000 : ℚ) < (pulseHistory false 5 3).signal ∧
    0 < (pulseHistory true 5 3 : Cell ℚ).signal ∧
    (pulseHistory true 5 3 : Cell ℚ).signal < 49/100000 := by
  decide +kernel

noncomputable section

def widen (q : Cell ℚ) : Cell ℝ :=
  ⟨q.matter, q.matterSide, q.clock, q.signal⟩

theorem advance_widen (h : ℚ) (a b c d : Cell ℚ) :
    widen (advanceCell h a b c d) = advanceCell (h : ℝ)
      (widen a) (widen b) (widen c) (widen d) := by
  simp [advanceCell, advanceLoaded, widen, area, spring]

theorem launch_widen (wall t : Bool) (z : ℤ) :
    widen (launchLayer wall t z) = launchLayer wall t z := by
  by_cases h₁ : z = 1 <;> by_cases h₀ : z = 0 <;>
    cases wall <;> cases t <;> simp [widen, launchLayer, h₁, h₀]

theorem history_widen (wall : Bool) (n : ℕ) (z : ℤ) :
    widen (pulseHistory wall n z) = pulseHistory wall n z := by
  induction n using Nat.twoStepInduction generalizing z with
  | zero => exact launch_widen _ _ _
  | one => exact launch_widen _ _ _
  | more n h₀ h₁ =>
    change widen (advanceCell (1/16 : ℚ) (pulseHistory wall n z)
      (pulseHistory wall (n+1) (z-1)) (pulseHistory wall (n+1) z)
      (pulseHistory wall (n+1) (z+1))) = _
    rw [advance_widen, h₀, h₁, h₁, h₁]
    push_cast
    rfl

def planar (f : ℤ → Cell ℝ) : Field :=
  ⟨fun x => ![((f (x 2)).matter : ℂ), ((f (x 2)).matterSide : ℂ), 0],
    fun x => ![((f (x 2)).clock : ℂ), ((f (x 2)).signal : ℂ), 0]⟩

private theorem plane_lap (f : ℤ → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (fun y => f (y 2)) x =
      spring (f (x 2-1)) (f (x 2)) (f (x 2+1)) := by
  norm_num [spring, scalarC19Laplacian, infiniteGeometry, c19Coord, c19Weight,
    Fin.sum_univ_succ, sub_eq_add_neg]
  ring

private theorem plane_area (f : ℤ → Cell ℝ) (x : CubicSite) :
    W (planar f) x = ![((area (f (x 2)) : ℝ) : ℂ), 0, 0] := by
  funext j
  fin_cases j <;> simp [planar, wedge, area]

private theorem plane_vector_lap (f g : ℤ → ℂ) (x : CubicSite) :
    lap (fun y => ![f (y 2), g (y 2), 0]) x =
      ![spring (f (x 2-1)) (f (x 2)) (f (x 2+1)),
        spring (g (x 2-1)) (g (x 2)) (g (x 2+1)), 0] := by
  funext j
  fin_cases j
  · exact plane_lap f x
  · exact plane_lap g x
  · simp [lap, scalarC19Laplacian]

set_option maxHeartbeats 500000 in
/-- The full complex V3.7 update preserves the real plane and gives the
four-component recurrence. No wall variable is held fixed. -/
theorem native_step (h : ℝ) (u v : ℤ → Cell ℝ) :
    next h (planar u) (planar v) =
      planar (fun z => advanceCell h (u z) (v (z-1)) (v z) (v (z+1))) := by
  have hg (x : CubicSite) : areaLap (planar v) x =
      ![spring ((area (v (x 2-1)) : ℝ) : ℂ) ((area (v (x 2)) : ℝ) : ℂ)
        ((area (v (x 2+1)) : ℝ) : ℂ), 0, 0] := by
    have hw : W (planar v) =
        (fun y => ![((area (v (y 2)) : ℝ) : ℂ), 0, 0]) := funext (plane_area v)
    change lap (W (planar v)) x = _
    rw [hw]
    simpa only [spring, mul_zero, sub_zero] using
      plane_vector_lap (fun z => ((area (v z) : ℝ) : ℂ)) (fun _ => 0) x
  have hp (x : CubicSite) : lap (planar v).chi x =
      ![spring ((v (x 2-1)).clock : ℂ) ((v (x 2)).clock : ℂ) ((v (x 2+1)).clock : ℂ),
        spring ((v (x 2-1)).signal : ℂ) ((v (x 2)).signal : ℂ) ((v (x 2+1)).signal : ℂ), 0] :=
    plane_vector_lap (fun z => ((v z).clock : ℂ)) (fun z => ((v z).signal : ℂ)) x
  unfold next
  conv_rhs => unfold planar
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    rw [advance, gradP, hg]
    fin_cases j <;>
      simp [planar, advanceCell, advanceLoaded, matterGradient, density, Fin.sum_univ_succ,
        c3Add, c3ScaleReal, adj, spring] <;> ring_nf <;> simp
  · funext x j
    rw [advance, gradC, hg, hp]
    fin_cases j <;>
      simp [planar, advanceCell, advanceLoaded, regulatorGradient, density, Fin.sum_univ_succ,
        c3Add, c3ScaleReal, adj, spring] <;> ring_nf <;> simp

theorem native_history (wall : Bool) (n : ℕ) :
    evolve (1/16) (planar (launchLayer wall false)) (planar (launchLayer wall true)) n =
      planar (pulseHistory wall n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [evolve, h₀, h₁, native_step]
    rfl

end
end YoungInterference.SlitPlanar
