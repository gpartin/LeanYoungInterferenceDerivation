/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LiveSlits
import LeanYoungInterferenceDerivation.Receiver
import Mathlib.Data.Int.Interval

/-! # Angular interference of the actual barrier-generated slit outputs -/

namespace YoungInterference.SlitDirectional

noncomputable section
open LiveSlits SlitPlanar Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics
open scoped BigOperators

def both : Port → Bool := fun _ => true
def sealed : Port → Bool := fun _ => false
def only (s : Port) : Port → Bool := fun t => decide (t = s)

/-- Read the change relative to the same live material plane with no cuts.
The control is subtracted only in the readout. -/
def excess (gates : Port → Bool) (n : ℕ) (x : CubicSite) : ℝ :=
  reading gates n x - reading sealed n x

private theorem outside_opening (x u : CubicSite) (n : ℕ) (s : Port)
    (outside : (5:ℤ)+(n:ℤ) < |x 0-s.center|)
    (hu : Causality.within x u n) : ¬ |u 0-s.center| ≤ 5 := by
  intro h
  have he := abs_add_le (x 0-u 0) (u 0-s.center)
  rw [show x 0-u 0+(u 0-s.center) = x 0-s.center by ring, abs_sub_comm (x 0) (u 0)] at he
  have hdist := (hu 0)
  omega

private theorem reading_agrees (g g' : Port → Bool) (n : ℕ) (x : CubicSite)
    (hl : g .left = g' .left ∨ (5:ℤ)+(n:ℤ) < |x 0-Port.center .left|)
    (hr : g .right = g' .right ∨ (5:ℤ)+(n:ℤ) < |x 0-Port.center .right|) :
    reading g n x = reading g' n x := by
  have hw (u : CubicSite) (hu : Causality.within x u n) : wallAt g u = wallAt g' u := by
    have hc (s : Port)
        (hs : g s = g' s ∨ (5:ℤ)+(n:ℤ) < |x 0-s.center|) :
        (g s && decide (|u 0-s.center| ≤ 5)) = (g' s && decide (|u 0-s.center| ≤ 5)) := by
      rcases hs with he | ho
      · rw [he]
      · simp [outside_opening x u n s ho hu]
    unfold wallAt
    rw [hc _ hl, hc _ hr]
  have he (t : Bool) :
      Causality.sameBox x n (initial g t) (initial g' t) := by
    intro u hu
    have h := hw u hu
    exact ⟨by simp only [initial, h], by simp only [initial, h]⟩
  have hv := (Causality.causal_box (1/16) _ _ _ _ n x (he false) (he true)).2
  exact congrArg Complex.re (congrFun hv 1)

/-- Up to six layers, a site's causal cone cannot touch both slit openings.
The exact nonlinear two-slit excess field is the sum of the two
single-opening excesses throughout that window. -/
theorem causal_aperture_split (n : ℕ) (hn : n ≤ 6) (x : CubicSite) :
    excess both n x = excess (only .left) n x + excess (only .right) n x := by
  have hd : (5:ℤ)+(n:ℤ) < |x 0-Port.center .left| ∨
      (5:ℤ)+(n:ℤ) < |x 0-Port.center .right| := by
    by_contra! h
    have hl := (abs_le.mp h.1).2
    have hr := (abs_le.mp h.2).1
    norm_num [Port.center] at hl hr
    omega
  rcases hd with hl | hr
  · have he := reading_agrees both (only .right) n x (Or.inr hl) (Or.inl rfl)
    have hz := reading_agrees (only .left) sealed n x (Or.inr hl) (Or.inl rfl)
    simp [excess, he, hz]
  · have he := reading_agrees both (only .left) n x (Or.inl rfl) (Or.inr hr)
    have hz := reading_agrees (only .right) sealed n x (Or.inl rfl) (Or.inr hr)
    simp [excess, he, hz]

theorem single_support (s : Port) (n : ℕ) (x : CubicSite)
    (outside : (5:ℤ)+(n:ℤ) < |x 0-s.center|) : excess (only s) n x = 0 := by
  have he : reading (only s) n x = reading sealed n x := by
    cases s
    · exact reading_agrees _ _ n x (Or.inr outside) (Or.inl rfl)
    · exact reading_agrees _ _ n x (Or.inl rfl) (Or.inr outside)
  simp [excess, he]

/-- Shift a site along the slit baseline, leaving depth and slit length free. -/
def offset (d : ℤ) (x : CubicSite) : CubicSite := fun j => if j = 0 then x j-d else x j

private theorem offset_neighbor (d : ℤ) (x : CubicSite) (v : C19Neighbor) :
    offset d (infiniteGeometry.neighbor x v) = infiniteGeometry.neighbor (offset d x) v := by
  funext j
  by_cases hj : j = 0
  · simp [offset, infiniteGeometry, hj]
    ring
  · simp [offset, infiniteGeometry, hj]

def shiftField (d : ℤ) (q : Field) : Field :=
  ⟨fun x => q.psi (offset d x), fun x => q.chi (offset d x)⟩

private theorem lap_offset (d : ℤ) (g : CubicSite → C3) (x : CubicSite) :
    lap (fun u => g (offset d u)) x = lap g (offset d x) := by
  funext j
  simp [lap, scalarC19Laplacian, offset_neighbor]

private theorem area_offset (d : ℤ) (q : Field) (x : CubicSite) :
    areaLap (shiftField d q) x = areaLap q (offset d x) :=
  lap_offset d (W q) x

private theorem next_offset (h : ℝ) (d : ℤ) (p q : Field) :
    next h (shiftField d p) (shiftField d q) = shiftField d (next h p q) := by
  unfold next
  conv_rhs => unfold shiftField
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x
    simp only [gradP, area_offset]
    rfl
  · funext x
    simp only [gradC, area_offset]
    change advance h _ _ (regulatorGradient _ _ _
      (lap (fun y => q.chi (offset d y)) x)) = _
    rw [lap_offset]
    rfl

private theorem evolve_offset (h : ℝ) (d : ℤ) (p q : Field) (n : ℕ) :
    evolve h (shiftField d p) (shiftField d q) n = shiftField d (evolve h p q n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [evolve, evolve, h₀, h₁, next_offset]

private theorem left_mask_shift (x : CubicSite) :
    wallAt (only .left) (offset 24 x) = wallAt (only .right) x := by
  have h : x 0-24-(-12) = x 0-12 := by ring
  simp [wallAt, only, Port.center, offset, h]
  rfl

private theorem initial_offset (t : Bool) :
    initial (only .right) t = shiftField 24 (initial (only .left) t) := by
  unfold initial
  conv_rhs => unfold shiftField
  congr 1
  · funext x
    dsimp only
    rw [left_mask_shift]
    rfl
  · funext x
    dsimp only
    rw [left_mask_shift]
    rfl

private theorem sealed_offset (t : Bool) :
    initial sealed t = shiftField 24 (initial sealed t) := by
  unfold initial
  conv_rhs => unfold shiftField
  rfl

/-- The right-aperture excess is the shifted left-aperture excess, proved
by equivariance of the full update and by matching the single incident launch. -/
theorem translate_single (n : ℕ) (x : CubicSite) :
    excess (only .right) n x = excess (only .left) n (offset 24 x) := by
  unfold excess reading encounter
  rw [initial_offset false, initial_offset true, evolve_offset]
  have he : evolve (1/16) (initial sealed false) (initial sealed true) n =
      shiftField 24 (evolve (1/16) (initial sealed false) (initial sealed true) n) := by
    conv_lhs => rw [sealed_offset false, sealed_offset true]
    rw [evolve_offset]
  conv_lhs => rw [he]
  rfl

def lineSite (y z i : ℤ) : CubicSite := ![i,y,z]

/-- A finite receiver across a downstream row, evaluated on the actual
transverse solid-wall excess. The Fourier weight is the same for all shots. -/
def angularRecord (g : Port → Bool) (n : ℕ) (y z : ℤ) (k : ℝ) : ℂ :=
  ∑ i ∈ Finset.Icc (-23 : ℤ) 23, phasor (k*(i:ℝ)) * (excess g n (lineSite y z i) : ℂ)

private def smallWindow : Finset ℤ := Finset.Icc (-11) 11

private def portWindow (s : Port) : Finset ℤ := smallWindow.map (Equiv.addRight s.center).toEmbedding

private theorem mem_portWindow (s : Port) (i : ℤ) :
    i ∈ portWindow s ↔ |i-s.center| ≤ 11 := by
  unfold portWindow smallWindow
  rw [Finset.mem_map, abs_le]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [Finset.mem_Icc] at hj
    change j+s.center = i at h
    omega
  · intro h
    refine ⟨i-s.center, Finset.mem_Icc.mpr h, ?_⟩
    change i-s.center+s.center = i
    ring

private theorem portWindow_subset (s : Port) : portWindow s ⊆ Finset.Icc (-23 : ℤ) 23 := by
  intro i hi
  rw [mem_portWindow, abs_le] at hi
  rw [Finset.mem_Icc]
  cases s <;> simp only [Port.center] at hi <;> omega

private theorem record_over_port (s : Port) (n : ℕ) (hn : n ≤ 6) (y z : ℤ) (k : ℝ) :
    angularRecord (only s) n y z k =
      ∑ i ∈ portWindow s, phasor (k*(i:ℝ)) * (excess (only s) n (lineSite y z i) : ℂ) := by
  unfold angularRecord
  symm
  apply Finset.sum_subset (portWindow_subset s)
  intro i _ h
  rw [mem_portWindow, not_le] at h
  have ho : (5:ℤ)+(n:ℤ) < |(lineSite y z i) 0-s.center| := by
    change (5:ℤ)+(n:ℤ) < |i-s.center|
    omega
  rw [single_support s n (lineSite y z i) ho, Complex.ofReal_zero, mul_zero]

private theorem line_offset (y z i : ℤ) :
    offset 24 (lineSite y z (i+12)) = lineSite y z (i-12) := by
  funext j
  fin_cases j <;> simp [offset, lineSite]
  omega

theorem angular_translation (n : ℕ) (hn : n ≤ 6) (y z : ℤ) (k : ℝ) :
    angularRecord (only .right) n y z k =
      phasor (24*k) * angularRecord (only .left) n y z k := by
  rw [record_over_port .right n hn, record_over_port .left n hn]
  simp only [portWindow, Finset.sum_map, Equiv.coe_toEmbedding, Port.center]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change phasor (k*((i+12:ℤ):ℝ))*↑(excess (only .right) n (lineSite y z (i+12))) =
    phasor (24*k)*(phasor (k*((i+(-12):ℤ):ℝ))*↑(excess (only .left) n (lineSite y z (i+(-12)))))
  rw [translate_single, line_offset]
  have he : i + (-12) = i-12 := by ring
  rw [he, show k*((i+12:ℤ):ℝ) = 24*k+k*((i-12:ℤ):ℝ) by push_cast; ring, phasor_add]
  ring

theorem angular_pair (n : ℕ) (hn : n ≤ 6) (y z : ℤ) (k : ℝ) :
    angularRecord both n y z k =
      (1+phasor (24*k))*angularRecord (only .left) n y z k := by
  have he : angularRecord both n y z k =
      angularRecord (only .left) n y z k + angularRecord (only .right) n y z k := by
    unfold angularRecord
    simp_rw [causal_aperture_split n hn, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  rw [he, angular_translation n hn]
  ring

/-- Young's angular factor from signals generated by the actual live wall,
in a finite window and after subtracting the solid-wall control. -/
theorem angular_young (n : ℕ) (hn : n ≤ 6) (y z : ℤ) (k : ℝ) :
    Complex.normSq (angularRecord both n y z k) =
      4*(Real.cos (12*k))^2 * Complex.normSq (angularRecord (only .left) n y z k) := by
  rw [angular_pair n hn, Complex.normSq_mul, reinforcement_factor,
    show 24*k/2 = 12*k by ring]

/-- Time demodulation preserves the slit factor throughout the exact causal
window. Temporal weights are independent of the opening and need not be
restricted to a single layer. -/
theorem angular_window_young (layers : Finset ℕ) (hwindow : ∀ n ∈ layers, n ≤ 6)
    (weight : ℕ → ℂ) (y z : ℤ) (k : ℝ) :
    Complex.normSq (∑ n ∈ layers, weight n * angularRecord both n y z k) =
      4*(Real.cos (12*k))^2 *
        Complex.normSq (∑ n ∈ layers, weight n * angularRecord (only .left) n y z k) := by
  have he : (∑ n ∈ layers, weight n * angularRecord both n y z k) =
      (1+phasor (24*k)) * ∑ n ∈ layers, weight n * angularRecord (only .left) n y z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [angular_pair n (hwindow n hn)]
    ring
  rw [he, Complex.normSq_mul, reinforcement_factor, show 24*k/2 = 12*k by ring]

end
end YoungInterference.SlitDirectional
