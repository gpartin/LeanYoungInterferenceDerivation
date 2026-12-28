/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitDirectional

/-! # Exact real two-coordinate update for the live slit geometry -/

namespace YoungInterference.SlitSheet

open LiveSlits SlitPlanar Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1.InfiniteDynamics
open scoped BigOperators

abbrev Point := ℤ × ℤ

def view (x : CubicSite) : Point := (x 0, x 2)

def move (x : Point) (a b : ℤ) : Point := (x.1+a, x.2+b)

section Arithmetic

variable {K : Type} [Field K]

/-- Sum the projected C19 bonds along the slit baseline and depth. -/
def bondLoad (f : Point → K) (x : Point) : K :=
  20*f x - 4*(f (move x (-1) 0)+f (move x 1 0)+f (move x 0 (-1))+f (move x 0 1)) -
    (f (move x (-1) (-1))+f (move x (-1) 1)+f (move x 1 (-1))+f (move x 1 1))

def nextSheet (old now : Point → Cell K) (x : Point) : Cell K :=
  advanceLoaded (1/16) (old x) (now x) (bondLoad (area ∘ now) x)
    (bondLoad (Cell.clock ∘ now) x) (bondLoad (Cell.signal ∘ now) x)

def seed (g : Port → Bool) (t : Bool) (x : Point) : Cell K :=
  launchLayer (wallAt g ![x.1,0,x.2]) t x.2

def history (g : Port → Bool) : ℕ → Point → Cell K
  | 0 => seed g false
  | 1 => seed g true
  | n+2 => nextSheet (history g n) (history g (n+1))

end Arithmetic

noncomputable section

def embed (q : Point → Cell ℝ) : Field :=
  ⟨fun x => ![((q (view x)).matter : ℂ), ((q (view x)).matterSide : ℂ), 0],
    fun x => ![((q (view x)).clock : ℂ), ((q (view x)).signal : ℂ), 0]⟩

private theorem scalar_load (f : Point → ℂ) (x : CubicSite) :
    scalarC19Laplacian infiniteGeometry (f ∘ view) x = bondLoad f (view x) := by
  norm_num [bondLoad, move, view, scalarC19Laplacian, infiniteGeometry,
    c19Coord, c19Weight, Fin.sum_univ_succ, Function.comp_def]
  ring

private theorem vector_load (f g : Point → ℂ) (x : CubicSite) :
    lap (fun y => ![f (view y), g (view y), 0]) x = ![bondLoad f (view x), bondLoad g (view x), 0] := by
  funext j
  fin_cases j
  · exact scalar_load f x
  · exact scalar_load g x
  · simp [lap, scalarC19Laplacian]

private theorem area_embed (f : Point → Cell ℝ) (x : CubicSite) :
    W (embed f) x = ![((area (f (view x)) : ℝ) : ℂ), 0, 0] := by
  funext j
  fin_cases j <;> simp [embed, wedge, area]

set_option maxHeartbeats 900000 in
theorem next_is_native (a b : Point → Cell ℝ) :
    next (1/16) (embed a) (embed b) = embed (nextSheet a b) := by
  have hg (x : CubicSite) : areaLap (embed b) x =
      ![((bondLoad (area ∘ b) (view x) : ℝ) : ℂ), 0, 0] := by
    change lap (W (embed b)) x = _
    rw [funext (area_embed b)]
    simpa [bondLoad, Function.comp_def] using
      vector_load (fun p => ((area (b p) : ℝ) : ℂ)) (fun _ => 0) x
  have hp (x : CubicSite) : lap (embed b).chi x =
      ![((bondLoad (Cell.clock ∘ b) (view x) : ℝ) : ℂ),
        ((bondLoad (Cell.signal ∘ b) (view x) : ℝ) : ℂ), 0] := by
    simpa [embed, bondLoad, Function.comp_def] using
      vector_load (fun p => ((b p).clock : ℂ)) (fun p => ((b p).signal : ℂ)) x
  unfold next
  conv_rhs => unfold embed
  apply congrArg₂ LeanEinstein.V37Substrate.State.mk
  · funext x j
    rw [advance, gradP, hg]
    fin_cases j <;>
      simp [embed, nextSheet, advanceLoaded, matterGradient, density, Fin.sum_univ_succ,
        c3Add, c3ScaleReal, adj] <;> ring_nf
  · funext x j
    rw [advance, gradC, hg, hp]
    fin_cases j <;>
      simp [embed, nextSheet, advanceLoaded, regulatorGradient, density, Fin.sum_univ_succ,
        c3Add, c3ScaleReal, adj] <;> ring_nf

private theorem seed_is_native (g : Port → Bool) (t : Bool) : embed (seed g t) = initial g t := by
  rfl

theorem history_is_native (g : Port → Bool) (n : ℕ) :
    embed (history g n) = encounter g n := by
  induction n using Nat.twoStepInduction with
  | zero => exact seed_is_native g false
  | one => exact seed_is_native g true
  | more n h₀ h₁ =>
    change embed (nextSheet (history g n) (history g (n+1))) =
      next (1/16) (encounter g n) (encounter g (n+1))
    rw [← h₀, ← h₁, next_is_native]

theorem reading_is_sheet (g : Port → Bool) (n : ℕ) (x : CubicSite) :
    reading g n x = (history g n (view x) : Cell ℝ).signal := by
  unfold reading
  rw [← history_is_native]
  simp [embed]

private theorem load_widen (f : Point → ℚ) (x : Point) :
    ((bondLoad f x : ℚ) : ℝ) = bondLoad (fun p => (f p : ℝ)) x := by
  simp [bondLoad]

private theorem area_widen (q : Cell ℚ) : ((area q : ℚ) : ℝ) = area (widen q) := by
  simp [area, widen]

private theorem loaded_widen (a b : Cell ℚ) (g c v : ℚ) :
    widen (advanceLoaded (1/16) a b g c v) =
      advanceLoaded (1/16) (widen a) (widen b) (g : ℝ) (c : ℝ) (v : ℝ) := by
  simp [widen, advanceLoaded]

private theorem seed_widen (g : Port → Bool) (t : Bool) (x : Point) :
    widen (seed g t x) = seed g t x := by
  unfold seed
  exact launch_widen _ _ _

theorem sheet_widen (g : Port → Bool) (n : ℕ) (x : Point) :
    widen (history g n x) = history g n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact seed_widen g false x
  | one => exact seed_widen g true x
  | more n h₀ h₁ =>
    simp only [history, nextSheet, loaded_widen, load_widen, Function.comp_apply, area_widen, h₀, h₁]
    have hc (i : Point) : ((history g (n+1) i : Cell ℚ).clock : ℝ) =
        (history g (n+1) i : Cell ℝ).clock := congrArg Cell.clock (h₁ i)
    have hv (i : Point) : ((history g (n+1) i : Cell ℚ).signal : ℝ) =
        (history g (n+1) i : Cell ℝ).signal := congrArg Cell.signal (h₁ i)
    simp only [hc,hv,Function.comp_def]

theorem reading_rational (g : Port → Bool) (n : ℕ) (x : CubicSite) :
    reading g n x = (((history g n (view x) : Cell ℚ).signal : ℚ) : ℝ) := by
  rw [reading_is_sheet]
  exact (congrArg Cell.signal (sheet_widen g n (view x))).symm

end
end YoungInterference.SlitSheet
