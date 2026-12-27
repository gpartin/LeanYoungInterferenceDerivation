/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitPlanar

/-! # A single launch and two openings on one exact V3.7 history -/

namespace YoungInterference.LiveSlits

noncomputable section
open SlitPlanar Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage1 LeanEinstein.Stage1.InfiniteDynamics

inductive Port where
  | left | right
  deriving DecidableEq

def Port.center : Port → ℤ
  | .left => -12
  | .right => 12

/-- In the initial wall geometry the openings are strips of width eleven,
with the second transverse coordinate free. This value is never consulted
by the update. -/
def wallAt (openPort : Port → Bool) (x : CubicSite) : Bool :=
  !(openPort .left && decide (|x 0-Port.center .left| ≤ 5) ||
    openPort .right && decide (|x 0-Port.center .right| ≤ 5))

/-- Only the two initial layers use material placement. Both cases use the
same upstream transverse source supported at depth zero on layer one. -/
def initial (openPort : Port → Bool) (now : Bool) : Field :=
  ⟨fun x => ![((launchLayer (wallAt openPort x) now (x 2) : Cell ℝ).matter : ℂ), 0, 0],
    fun x => ![((launchLayer (wallAt openPort x) now (x 2) : Cell ℝ).clock : ℂ),
      ((launchLayer (wallAt openPort x) now (x 2) : Cell ℝ).signal : ℂ), 0]⟩

def encounter (openPort : Port → Bool) : ℕ → Field :=
  evolve (1/16) (initial openPort false) (initial openPort true)

theorem exact_action (openPort : Port → Bool) : FreelyEvolves (1/16) (encounter openPort) :=
  free _ _ _

def reading (openPort : Port → Bool) (n : ℕ) (x : CubicSite) : ℝ :=
  ((encounter openPort n).chi x 1).re

def detector (s : Port) (y z : ℤ) : CubicSite := ![s.center, y, z]

theorem no_preplaced_exit_signal (openPort : Port → Bool) (x : CubicSite) (hx : x 2 ≠ 0) :
    reading openPort 0 x = 0 ∧ reading openPort 1 x = 0 := by
  simp [reading, encounter, evolve, initial, launchLayer, hx]

/-- Keep the same material preparation and remove only the transverse
incident component from the initial layer. -/
def withoutLaunch (q : Field) : Field :=
  ⟨q.psi, fun x => ![q.chi x 0, 0, 0]⟩

private def axialOnly (q : Field) : Prop :=
  ∀ x : CubicSite, ∀ j : Fin 3, j ≠ 0 → q.psi x j = 0 ∧ q.chi x j = 0

private theorem remove_incident_axial (openPort : Port → Bool) (t : Bool) :
    axialOnly (withoutLaunch (initial openPort t)) := by
  intro x j hj
  fin_cases j <;> simp_all [withoutLaunch, initial]

private theorem preserves_axial (h : ℝ) (p q : Field) (hp : axialOnly p) (hq : axialOnly q) :
    axialOnly (next h p q) := by
  have hW : W q = 0 := by
    funext x j
    obtain ⟨hp₁, hc₁⟩ := hq x 1 (by decide)
    obtain ⟨hp₂, hc₂⟩ := hq x 2 (by decide)
    fin_cases j <;> simp [wedge, hp₁, hp₂, hc₁, hc₂]
  have hG (x : CubicSite) : areaLap q x = 0 := by
    unfold areaLap
    rw [hW]
    funext j
    simp [lap, scalarC19Laplacian]
  have hadj (c : C3) : adj c 0 = 0 := by
    funext j
    fin_cases j <;> simp [adj]
  intro x j hj
  obtain ⟨hp₀, hc₀⟩ := hp x j hj
  obtain ⟨hp₁, hc₁⟩ := hq x j hj
  have hH : lap q.chi x j = 0 := by
    simp [lap, scalarC19Laplacian, fun y => (hq y j hj).2]
  constructor
  · simp [next, advance, gradP, matterGradient, c3Add, c3ScaleReal, hG, hadj, hp₀, hp₁]
  · simp [next, advance, gradC, regulatorGradient, c3Add, c3ScaleReal, hG, hadj, hc₀, hc₁, hH]

private theorem unlit_axial (openPort : Port → Bool) (n : ℕ) :
    axialOnly (evolve (1/16) (withoutLaunch (initial openPort false))
      (withoutLaunch (initial openPort true)) n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact remove_incident_axial _ _
  | one => exact remove_incident_axial _ _
  | more m h₀ h₁ =>
    rw [evolve]
    exact preserves_axial _ _ _ h₀ h₁

/-- The wall can evolve in both axial fields, but it produces no transverse
signal anywhere when the incident launch is omitted. -/
theorem dark_without_incident (openPort : Port → Bool) (n : ℕ) (x : CubicSite) :
    (evolve (1/16) (withoutLaunch (initial openPort false))
      (withoutLaunch (initial openPort true)) n).chi x 1 = 0 :=
  (unlit_axial openPort n x 1 (by decide)).2

/-- The reciprocal area channel is identically zero in the matched dark
wall history. Any material escape there occurs in the axial dynamics. -/
theorem unlit_area_zero (openPort : Port → Bool) (n : ℕ) :
    W (evolve (1/16) (withoutLaunch (initial openPort false))
      (withoutLaunch (initial openPort true)) n) = 0 := by
  funext x j
  obtain ⟨hp₁,hc₁⟩ := unlit_axial openPort n x 1 (by decide)
  obtain ⟨hp₂,hc₂⟩ := unlit_axial openPort n x 2 (by decide)
  fin_cases j <;> simp only [W, wedge, hp₁, hc₁, hp₂, hc₂,
    mul_zero, zero_mul, sub_zero, Pi.zero_apply] <;> rfl

private theorem wall_local (openPort : Port → Bool) (s : Port) (y z : ℤ)
    (x : CubicSite) (hx : Causality.within (detector s y z) x 5) :
    wallAt openPort x = !openPort s := by
  have h := hx 0
  cases s
  · change |x 0-(-12)| ≤ (5 : ℤ) at h
    rw [sub_neg_eq_add] at h
    have hn : ¬|x 0-(12:ℤ)| ≤ 5 := by
      intro hh
      have hupper := (abs_le.mp h).2
      have hlower := (abs_le.mp hh).1
      omega
    simp [wallAt, Port.center, h, hn]
  · change |x 0-12| ≤ (5 : ℤ) at h
    have hn : ¬|x 0+(12:ℤ)| ≤ 5 := by
      intro hh
      have hupper := (abs_le.mp hh).2
      have hlower := (abs_le.mp h).1
      omega
    simp [wallAt, Port.center, h, hn]

private theorem reading_in_constant_wall (openPort : Port → Bool) (x : CubicSite) (n : ℕ)
    (solid : Bool) (hwall : ∀ u, Causality.within x u n → wallAt openPort u = solid) :
    reading openPort n x = (pulseHistory solid n (x 2) : Cell ℝ).signal := by
  have he (t : Bool) : Causality.sameBox x n (initial openPort t) (planar (launchLayer solid t)) := by
    intro u hu
    have hw := hwall u hu
    constructor
    · simp [initial, planar, hw, launchLayer]
    · simp [initial, planar, hw]
  have hh := (Causality.causal_box (1/16) _ _ _ _ n x (he false) (he true)).2
  rw [native_history] at hh
  have hc := congrArg Complex.re (congrFun hh 1)
  simpa [reading, encounter, planar] using hc

/-- Use the exact finite causal cone to read the same three-dimensional
encounter at either opening. The independent planar reference is used only
where its initial values agree at every site in that cone. -/
theorem reading_as_planar (openPort : Port → Bool) (s : Port) (y z : ℤ) (n : ℕ) (hn : n ≤ 5) :
    reading openPort n (detector s y z) =
      (pulseHistory (!openPort s) n z : Cell ℝ).signal := by
  change reading openPort n (detector s y z) =
    (pulseHistory (!openPort s) n ((detector s y z) 2) : Cell ℝ).signal
  exact reading_in_constant_wall openPort _ n _
    (fun u hu => wall_local openPort s y z u (Causality.within_mono hn hu))

/-- The detector between the two openings initially sees the same wall
throughout its causal cone as the sealed detector. -/
theorem middle_reads_solid (openPort : Port → Bool) (y z : ℤ) (n : ℕ) (hn : n ≤ 5) :
    reading openPort n ![0,y,z] = (pulseHistory true n z : Cell ℝ).signal := by
  let x : CubicSite := ![0,y,z]
  change reading openPort n x = (pulseHistory true n (x 2) : Cell ℝ).signal
  apply reading_in_constant_wall
  intro u hu
  have hsmall := Causality.within_mono hn hu 0
  change |u 0-0| ≤ (5:ℤ) at hsmall
  rw [sub_zero] at hsmall
  have hleft : ¬|u 0+12| ≤ 5 := by
    intro ha
    have hupper := (abs_le.mp ha).2
    have hlower := (abs_le.mp hsmall).1
    omega
  have hright : ¬|u 0-12| ≤ 5 := by
    intro ha
    have hupper := (abs_le.mp hsmall).2
    have hlower := (abs_le.mp ha).1
    omega
  simp [wallAt, Port.center, hleft, hright]

private theorem signal_cast (b : Bool) (n : ℕ) (z : ℤ) :
    ((pulseHistory b n z : Cell ℚ).signal : ℝ) = (pulseHistory b n z : Cell ℝ).signal :=
  congrArg Cell.signal (history_widen b n z)

/-- The exact test has one incident launch. At each opening the transverse
reading is stronger than when that same opening is filled. Both controls
are positive, so this test quantifies partial transmission. -/
theorem opening_advantage (s : Port) (y : ℤ) (n : ℕ) (z : ℤ)
    (receiver : (n = 4 ∧ z = 2) ∨ (n = 5 ∧ z = 3))
    (openShot sealedShot : Port → Bool)
    (opened : openShot s = true) (sealed : sealedShot s = false) :
    0 < reading sealedShot n (detector s y z) ∧
      reading sealedShot n (detector s y z) < reading openShot n (detector s y z) := by
  have hn : n ≤ 5 := by rcases receiver with h | h <;> omega
  rw [reading_as_planar openShot s y z n hn, reading_as_planar sealedShot s y z n hn,
    opened, sealed]
  simp only [Bool.not_true, Bool.not_false]
  rw [← signal_cast, ← signal_cast]
  rcases rational_transmission with ⟨ha, hb, hc, hd, he, hf⟩
  rcases receiver with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hstrict := lt_trans hc (lt_trans (by norm_num : (6/1000 : ℚ) < 12/1000) ha)
    constructor
    · exact_mod_cast hb
    · exact_mod_cast hstrict
  · have hstrict := lt_trans hf (lt_trans (by norm_num : (49/100000 : ℚ) < 78/100000) hd)
    constructor
    · exact_mod_cast he
    · exact_mod_cast hstrict

/-- Both openings belong to one running history. The first observation is
one site beyond the wall and the second one site farther downstream. Each
beats the matching sealed-opening control with identical incident data. -/
theorem one_launch_two_openings (y : ℤ) (n : ℕ) (z : ℤ)
    (receiver : (n = 4 ∧ z = 2) ∨ (n = 5 ∧ z = 3)) :
    ∀ s, 0 < reading (fun t => decide (t ≠ s)) n (detector s y z) ∧
      reading (fun t => decide (t ≠ s)) n (detector s y z) <
        reading (fun _ => true) n (detector s y z) := by
  intro s
  exact opening_advantage s y n z receiver _ _ rfl (by simp)

/-- When both openings are present, the two stronger readings coexist on
the same history with a weaker reading between the openings. -/
theorem two_local_outputs (y : ℤ) (n : ℕ) (z : ℤ)
    (receiver : (n = 4 ∧ z = 2) ∨ (n = 5 ∧ z = 3)) :
    0 < reading (fun _ => true) n ![0,y,z] ∧
      ∀ s, reading (fun _ => true) n ![0,y,z] <
        reading (fun _ => true) n (detector s y z) := by
  have hn : n ≤ 5 := by rcases receiver with h | h <;> omega
  have hm := middle_reads_solid (fun _ => true) y z n hn
  have hs (s : Port) : reading (fun t => decide (t ≠ s)) n (detector s y z) =
      reading (fun _ => true) n ![0,y,z] := by
    rw [reading_as_planar _ _ _ _ _ hn, hm]
    simp
  constructor
  · rw [← hs .left]
    exact (one_launch_two_openings y n z receiver .left).1
  · intro s
    rw [← hs s]
    exact (one_launch_two_openings y n z receiver s).2

end
end YoungInterference.LiveSlits
