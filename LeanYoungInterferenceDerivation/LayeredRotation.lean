/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredMargin

/-! # The complete projected C19 area in a rotating matter frame -/
namespace YoungInterference.LayeredRotation

open SlitPlanar SlitSheet
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

def phaseCell (z : ℂ) (q : Cell ℂ) : Cell ℂ :=
  ⟨z*q.matter, z*q.matterSide, q.clock, q.signal⟩

def gaugeBond (phase f : Point → ℂ) (x : Point) : ℂ :=
  conj (phase x)*bondLoad (fun y => phase y*f y) x

theorem gauge_area_load (phase : Point → ℂ) (q : Point → Cell ℂ) (x : Point) :
    conj (phase x)*bondLoad (fun y => area (phaseCell (phase y) (q y))) x =
      gaugeBond phase (area ∘ q) x := by
  have he (y : Point) : area (phaseCell (phase y) (q y)) = phase y*area (q y) := by
    simp only [phaseCell, area]
    ring
  simp only [he, gaugeBond, Function.comp_apply]

/-- Spatial coupling depends on the phase difference across each
bond. The native face and diagonal weights are preserved. -/
theorem gauge_bond_expand (phase f : Point → ℂ) (x : Point)
    (hx : Complex.normSq (phase x) = 1) :
    let term := fun a b =>
      conj (phase x)*phase (move x a b)*f (move x a b)
    gaugeBond phase f x =
      20*f x - 4*(term (-1) 0 + term 1 0 + term 0 (-1) + term 0 1) -
        (term (-1) (-1) + term (-1) 1 + term 1 (-1) + term 1 1) := by
  have hunit : conj (phase x)*phase x = 1 := by
    rw [mul_comm, Complex.mul_conj, hx]
    norm_num
  unfold gaugeBond bondLoad
  dsimp only
  linear_combination 20*f x*hunit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The fixed per-layer rotation splits into symmetric cosine and skew
sine terms. Co-rotation shifts the stiffness without changing the step. -/
theorem rotating_centered_split (C K A : V →ₗ[ℝ] V) (a b c : V) :
    (C c+K c)-(2:ℝ) • b+(C a-K a)+A b =
      C ((c-b)-(b-a)) + K (c-a) + (A b+(2:ℝ) • (C b-b)) := by
  simp only [map_sub, smul_sub, two_smul]
  abel

def weightedEnergy (C A : V →ₗ[ℝ] V) (a b : V) : ℝ :=
  ⟪b-a, C (b-a)⟫ + ⟪b, A a⟫

/-- With the exact skew term retained, the centered energy only receives
work from the residual when the reference stiffness is fixed. -/
theorem weighted_energy_step (C K A : V →ₗ[ℝ] V)
    (hC : Centered.symmetric C) (hA : Centered.symmetric A)
    (hK : ∀ z, ⟪z,K z⟫ = 0) (a b c r : V)
    (hs : C ((c-b)-(b-a)) + K (c-a) + A b = r) :
    weightedEnergy C A b c - weightedEnergy C A a b = ⟪c-a,r⟫ := by
  have hsum : (c-b)+(b-a) = c-a := by abel
  have hquad (u v : V) :
      ⟪u, C u⟫ - ⟪v, C v⟫ = ⟪u+v, C (u-v)⟫ := by
    simp only [map_sub, inner_add_left, inner_sub_right, hC u v]
    ring
  have hc : ⟪c, A b⟫ - ⟪b, A a⟫ = ⟪c-a, A b⟫ := by
    rw [inner_sub_left, hA b a]
  calc
    _ = (⟪c-b,C (c-b)⟫ - ⟪b-a,C (b-a)⟫) + (⟪c,A b⟫-⟪b,A a⟫) := by
      unfold weightedEnergy
      ring
    _ = _ := by
      rw [hquad, hsum, hc, ← hs]
      simp only [inner_add_right, hK, add_zero]

/-- A time-dependent spatial block retains its drift in the weighted
energy balance. A coordinate rotation alone cannot discard this work. -/
theorem weighted_energy_drift (C K A B : V →ₗ[ℝ] V)
    (hC : Centered.symmetric C) (hA : Centered.symmetric A)
    (hK : ∀ z, ⟪z,K z⟫ = 0) (a b c r : V)
    (hs : C ((c-b)-(b-a)) + K (c-a) + A b = r) :
    weightedEnergy C B b c - weightedEnergy C A a b =
      ⟪c-a,r⟫ + ⟪c,B b-A b⟫ := by
  have hd : weightedEnergy C B b c - weightedEnergy C A b c = ⟪c,B b-A b⟫ := by
    rw [inner_sub_right]
    unfold weightedEnergy
    ring
  calc
    _ = (weightedEnergy C A b c - weightedEnergy C A a b) +
        (weightedEnergy C B b c - weightedEnergy C A b c) := by ring
    _ = _ := by rw [hd, weighted_energy_step C K A hC hA hK _ _ _ _ hs]

/-- On the principal scalar block, the frame cosine must stay above
this threshold to avoid a negative effective stiffness. -/
theorem effective_stiffness_nonneg (h m c : ℝ) (hc : 1-h^2*m/2 ≤ c) :
    0 ≤ h^2*m+2*c-2 := by linarith

/-- Keeping the vacuum angle below its native angle forces a residual
wall lag or an intersite twist when the native angles differ. -/
theorem phase_tradeoff (preferredWall preferredVacuum wallFrame vacuumFrame : ℝ)
    (h : vacuumFrame ≤ preferredVacuum) :
    (preferredWall-preferredVacuum)/2 ≤
      max |preferredWall-wallFrame| |wallFrame-vacuumFrame| := by
  have hWall := (le_abs_self (preferredWall-wallFrame)).trans
    (le_max_left |preferredWall-wallFrame| |wallFrame-vacuumFrame|)
  have hBond := (le_abs_self (wallFrame-vacuumFrame)).trans
    (le_max_right |preferredWall-wallFrame| |wallFrame-vacuumFrame|)
  linarith

end
end YoungInterference.LayeredRotation
