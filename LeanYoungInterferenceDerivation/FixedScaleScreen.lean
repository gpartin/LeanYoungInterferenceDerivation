/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.FixedScaleWall

/-! # Weak coupling and the unsubtracted coarse screen -/
namespace YoungInterference.FixedScaleScreen

open scoped BigOperators ComplexConjugate Topology
open Filter SlitPlanar SlitSheet

noncomputable section

section PeriodicSheet
variable {G : Type*} [AddCommGroup G] [Fintype G]

def pairLoad {K : Type*} [Ring K] (d : G) (f : G → K) (x : G) : K :=
  2*f x-f (x+d)-f (x-d)

def fullLoad {K : Type*} [Ring K] (a b : G) (f : G → K) (x : G) : K :=
  4*pairLoad a f x+4*pairLoad b f x+pairLoad (a+b) f x+pairLoad (a-b) f x

private theorem shift_pairing (d : G) (w f : G → ℂ) :
    (∑ x, w x*f (x+d)) = ∑ x, w (x-d)*f x := by
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun x => ?_)
  simp

private theorem pair_test (d : G) (w f : G → ℂ) :
    (∑ x, w x*pairLoad d f x) = ∑ x, pairLoad d w x*f x := by
  simp only [pairLoad, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [shift_pairing d, show (∑ x, w x*f (x-d)) = ∑ x, w (x+d)*f x by
    simpa only [sub_eq_add_neg, neg_neg] using shift_pairing (-d) w f]
  have hconst : (∑ x, w x*(2*f x)) = ∑ x, (2*w x)*f x :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hconst]
  ring

/-- Summation by parts through the complete projected C19 stencil.
The field can have jumps. All spatial differences can be put on the test. -/
theorem move_bonds_to_test (a b : G) (w f : G → ℂ) :
    (∑ x, w x*fullLoad a b f x) = ∑ x, fullLoad a b w x*f x := by
  unfold fullLoad
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  simp_rw [show ∀ x y : ℂ, x*(4*y) = 4*(x*y) by intros; ring,
    show ∀ x y : ℂ, (4*x)*y = 4*(x*y) by intros; ring,
    ← Finset.mul_sum, pair_test]

def characterPairSymbol (w : Character G) (d : G) : ℂ :=
  2-w (Multiplicative.ofAdd d)-w (Multiplicative.ofAdd (-d))

omit [Fintype G] in
private theorem pair_character (w : Character G) (d x : G) :
    pairLoad d (fun j => w (Multiplicative.ofAdd j)) x =
      characterPairSymbol w d*w (Multiplicative.ofAdd x) := by
  have h (x y : G) : w (Multiplicative.ofAdd (x+y)) =
      w (Multiplicative.ofAdd x)*w (Multiplicative.ofAdd y) := map_mul w _ _
  simp only [pairLoad, characterPairSymbol, sub_eq_add_neg, h]
  ring

/-- The raw phase-sensitive detector measures the exact stencil symbol
even when its input field is rough at a material interface. -/
theorem projected_receiver_symbol (a b : G) (w : Character G) (f : G → ℂ) :
    detect w (fullLoad a b f) =
      (4*characterPairSymbol w a+4*characterPairSymbol w b+
        characterPairSymbol w (a+b)+characterPairSymbol w (a-b))*detect w f := by
  unfold detect
  rw [move_bonds_to_test, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [fullLoad, pair_character]
  ring

theorem periodic_load_is_native {K : Type} [Field K]
    (P Q : ℕ) (f : ZMod P × ZMod Q → K) (x : Point) :
    bondLoad (fun y : Point => f (y.1, y.2)) x =
      fullLoad (1,0) (0,1) f (x.1, x.2) := by
  have h (u v : ℤ) :
      ((move x u v).1 : ZMod P) = (x.1 : ZMod P)+(u : ZMod P) ∧
        ((move x u v).2 : ZMod Q) = (x.2 : ZMod Q)+(v : ZMod Q) := by
    simp [move]
  have hneg (u : ZMod P) (v : ZMod Q) : -(u,v) = (-u,-v) := rfl
  simp only [bondLoad, fullLoad, pairLoad, (h _ _).1, (h _ _).2,
    Int.cast_zero, Int.cast_one, Int.cast_neg, sub_eq_add_neg, hneg,
    Prod.mk_add_mk, neg_zero, add_zero, zero_add]
  ring_nf

/-- A smooth receiver test can bound the weak C19 error with only a
mass bound on the rough field. The remainder belongs to the test. -/
theorem test_residual_bound (a b : G) (w f lap : G → ℂ) (mesh defect : ℝ)
    (ht : ∀ x, ‖fullLoad a b w x / ((mesh : ℂ)^2)-lap x‖ ≤ defect) :
    ‖(∑ x, w x * (fullLoad a b f x / ((mesh : ℂ)^2))) - ∑ x, lap x*f x‖ ≤
      defect * ∑ x, ‖f x‖ := by
  have hsum :
      (∑ x, w x * (fullLoad a b f x / ((mesh : ℂ)^2))) =
        ∑ x, (fullLoad a b w x / ((mesh : ℂ)^2))*f x := by
    simp only [← mul_div_assoc, div_mul_eq_mul_div₀, ← Finset.sum_div]
    rw [move_bonds_to_test]
  rw [hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)

def regulatorRate (q : Cell ℂ) : ℂ :=
  (LayeredWellProduct.density q.matter q.matterSide +
    LayeredWellProduct.well (LayeredWellProduct.density q.clock q.signal) : ℝ)

/-- The exact weak signal force retains the live wall. Moving the area
load to the receiver differentiates the product with the matter field. -/
theorem weak_signal_force (a b : G) (test : G → ℂ) (q : G → Cell ℂ) :
    (∑ i, test i *
      (-(regulatorRate (q i))*(q i).signal-2*fullLoad a b (Cell.signal ∘ q) i+
        (2/361)*conj (q i).matter*fullLoad a b (area ∘ q) i)) =
      (∑ i, -test i*regulatorRate (q i)*(q i).signal) -
        2*(∑ i, fullLoad a b test i*(q i).signal) +
        (2/361)*(∑ i, fullLoad a b (fun j => test j*conj (q j).matter) i*area (q i)) := by
  calc
    _ = (∑ i, -test i*regulatorRate (q i)*(q i).signal) -
          2*(∑ i, test i*fullLoad a b (Cell.signal ∘ q) i) +
          (2/361)*(∑ i, (test i*conj (q i).matter)*fullLoad a b (area ∘ q) i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [move_bonds_to_test, move_bonds_to_test]; rfl

end PeriodicSheet

section CoreBlocks

open C19Core.CoarseGraining
variable {Site Block : Type} [Fintype Site]

/-- Core's block mean bound transfers to the measured transverse χ
component of its full complex state. -/
theorem coarse_chi_from_core (blocks : Partition Site Block) (q r : VectorLayer Site)
    (b : Block) :
    ‖(vectorBlockMean blocks q b).2 1-(vectorBlockMean blocks r b).2 1‖ ≤ ‖q-r‖ := by
  let v := vectorBlockMean blocks q b-vectorBlockMean blocks r b
  change ‖v.2 1‖ ≤ ‖q-r‖
  exact (norm_le_pi_norm v.2 1).trans
    ((norm_snd_le v).trans (vector_block_error blocks q r b))

def covariance (blocks : Partition Site Block) (f g : Site → ℂ) (b : Block) : ℂ :=
  blocks.mean (fun i => (f i-blocks.mean f b)*(g i-blocks.mean g b)) b

/-- Two Core block means alone do not specify the coarse area channel.
Both correlations are exact observables of the same native state. -/
theorem coarse_area_correlations (blocks : Partition Site Block) (q : Site → Cell ℂ)
    (b : Block) :
    blocks.mean (area ∘ q) b =
      area ⟨blocks.mean (Cell.matter ∘ q) b, blocks.mean (Cell.matterSide ∘ q) b,
        blocks.mean (Cell.clock ∘ q) b, blocks.mean (Cell.signal ∘ q) b⟩ +
      (covariance blocks (Cell.clock ∘ q) (Cell.matterSide ∘ q) b -
        covariance blocks (Cell.signal ∘ q) (Cell.matter ∘ q) b) := by
  unfold area covariance
  change blocks.mean (fun i => (Cell.clock ∘ q) i*(Cell.matterSide ∘ q) i -
        (Cell.signal ∘ q) i*(Cell.matter ∘ q) i) b = _
  rw [mean_sub, mean_product blocks (Cell.clock ∘ q) (Cell.matterSide ∘ q) b,
    mean_product blocks (Cell.signal ∘ q) (Cell.matter ∘ q) b]
  ring

end CoreBlocks

/-- One raw coherent screen sample on the same native history. The event
coordinates and complex clock weights describe the receiver footprint. -/
def coarseRecord (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (events : Finset (ℕ × Point)) (w : ℕ × Point → ℂ) : ℂ :=
  ∑ e ∈ events, w e * (FixedScaleWall.flight s c (e.1+1) e.2).signal

def referenceRecord (events : Finset (ℕ × Point)) (w read : ℕ × Point → ℂ) : ℂ :=
  ∑ e ∈ events, w e*read e

theorem coarse_record_error (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (events : Finset (ℕ × Point)) (w read : ℕ × Point → ℂ) (err : ℝ)
    (he : ∀ e ∈ events, ‖(FixedScaleWall.flight s c (e.1+1) e.2).signal-read e‖ ≤ err) :
    ‖coarseRecord s c events w-referenceRecord events w read‖ ≤ (∑ e ∈ events, ‖w e‖)*err := by
  unfold coarseRecord referenceRecord
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he' => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (he e he') (norm_nonneg _)

section Apertures
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A raw exit line from one native history. The gate is applied to the
readout only and leaves every native force and all source data intact. -/
def exitLine (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (line : G → Point) (samples : Finset ℕ) (clock : ℕ → ℂ) (g : G) : ℂ :=
  ∑ n ∈ samples, clock n*(FixedScaleWall.flight s c (n+1) (line g)).signal

def onPatch (S : Finset G) (f : G → ℂ) (g : G) : ℂ :=
  if g ∈ S then f g else 0

def remainderPatch (S : Finset G) (d : G) (f : G → ℂ) (g : G) : ℂ :=
  if g ∉ S ∧ g-d ∉ S then f g else 0

/-- Translation on the same exit line gives the phase factor. The error
retains both mismatched aperture traces and direct wall transmission.
Each summand is read from the one raw exit line. -/
theorem raw_aperture_bound (w : Character G) (f : G → ℂ) (S : Finset G) (d : G)
    (hd : ∀ x ∈ S, x-d ∉ S) :
    let left := onPatch S f
    let right := fun g => if g-d ∈ S then f g else 0
    ‖detect w f-(1+w (Multiplicative.ofAdd d))*detect w left‖ ≤
      ‖detect w (fun g => right g-translate d left g)‖ + ‖detect w (remainderPatch S d f)‖ := by
  dsimp only
  let left := onPatch S f
  let right : G → ℂ := fun g => if g-d ∈ S then f g else 0
  have hsplit : f = fun x => left x+right x+remainderPatch S d f x := by
    funext x
    by_cases hl : x ∈ S
    · have hr := hd x hl
      simp [left, right, remainderPatch, onPatch, hl, hr]
    · by_cases hr : x-d ∈ S <;> simp [left, right, remainderPatch, onPatch, hl, hr]
  have hdet : detect w f = detect w left+detect w right+detect w (remainderPatch S d f) := by
    conv_lhs => rw [hsplit]
    rw [detect_add, detect_add]
  change ‖detect w f-(1+w (Multiplicative.ofAdd d))*detect w left‖ ≤
    ‖detect w (fun g => right g-translate d left g)‖ + ‖detect w (remainderPatch S d f)‖
  rw [hdet, detect_sub, detect_translate]
  have he : detect w left+detect w right+detect w (remainderPatch S d f)-
      (1+w (Multiplicative.ofAdd d))*detect w left =
      (detect w right-w (Multiplicative.ofAdd d)*detect w left)+
        detect w (remainderPatch S d f) := by ring
  rw [he]
  exact norm_add_le _ _

theorem raw_aperture_power (w : Character G) (f : G → ℂ) (S : Finset G) (d : G) (phase : ℝ)
    (hd : ∀ x ∈ S, x-d ∉ S) (hp : w (Multiplicative.ofAdd d) = phasor phase) :
    let left := onPatch S f
    let right := fun g => if g-d ∈ S then f g else 0
    let E := ‖detect w (fun g => right g-translate d left g)‖ + ‖detect w (remainderPatch S d f)‖
    |Complex.normSq (detect w f)-4*Real.cos (phase/2)^2*Complex.normSq (detect w left)| ≤
      E*(2*‖(1+phasor phase)*detect w left‖+E) := by
  dsimp only
  have h := raw_aperture_bound w f S d hd
  dsimp only at h
  rw [hp] at h
  simpa only [Complex.normSq_mul, reinforcement_factor] using
    LocalDetector.intensity_error _ _ _ (by positivity) h

set_option maxHeartbeats 450000 in
/-- A finite screen-to-exit propagation error remains in the power bound.
In particular, shrinking the mesh does not assert that a finite screen
is in the infinite-distance angular regime. -/
theorem finite_screen_power_error (w : Character G) (raw : ℂ)
    (f : G → ℂ) (S : Finset G) (d : G) (phase : ℝ)
    (hd : ∀ x ∈ S, x-d ∉ S) (hp : w (Multiplicative.ofAdd d) = phasor phase) :
    let left := onPatch S f
    let right := fun g => if g-d ∈ S then f g else 0
    let E := ‖raw-detect w f‖ + (‖detect w (fun g => right g-translate d left g)‖ +
      ‖detect w (remainderPatch S d f)‖)
    |Complex.normSq raw-4*Real.cos (phase/2)^2*Complex.normSq (detect w left)| ≤
      E*(2*‖(1+phasor phase)*detect w left‖+E) := by
  dsimp only
  have h := raw_aperture_bound w f S d hd
  dsimp only at h
  rw [hp] at h
  let predicted := (1+phasor phase)*detect w (onPatch S f)
  let E := ‖raw-detect w f‖ +
    (‖detect w (fun g => (if g-d ∈ S then f g else 0)-translate d (onPatch S f) g)‖ +
      ‖detect w (remainderPatch S d f)‖)
  have hE : 0 ≤ E := add_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have ht : ‖raw-predicted‖ ≤ ‖raw-detect w f‖+‖detect w f-predicted‖ := by
    rw [show raw-predicted = (raw-detect w f)+(detect w f-predicted) by ring]
    exact norm_add_le _ _
  have he := LocalDetector.intensity_error raw predicted E hE
    (ht.trans (add_le_add le_rfl h))
  simpa only [E, predicted, Complex.normSq_mul, reinforcement_factor] using he

end Apertures

/-- The continuum Young factor follows from the separate propagation,
aperture mismatch, and wall-transmission limits. Both the exit line and
the raw screen are taken from each one-packet live history. -/
theorem raw_power_from_aperture_limits {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ)
    (events : ℕ → Finset (ℕ × Point)) (weights : ℕ → ℕ × Point → ℂ)
    (line : ℕ → G → Point) (samples : ℕ → Finset ℕ) (clock : ℕ → ℕ → ℂ)
    (characters : ℕ → Character G) (patch : Finset G) (d : G)
    (phase : ℝ) (envelope : ℂ)
    (hd : ∀ x ∈ patch, x-d ∉ patch)
    (hp : ∀ n, characters n (Multiplicative.ofAdd d) = phasor phase) :
    let F := fun n => exitLine (s n) (c n) (line n) (samples n) (clock n)
    let raw := fun n => coarseRecord (s n) (c n) (events n) (weights n)
    let left := fun n => onPatch patch (F n)
    let right := fun n g => if g-d ∈ patch then F n g else 0
    Tendsto (fun n => raw n-detect (characters n) (F n)) atTop (𝓝 0) →
    Tendsto (fun n => ‖detect (characters n) (fun g => right n g-translate d (left n) g)‖)
      atTop (𝓝 0) →
    Tendsto (fun n => ‖detect (characters n) (remainderPatch patch d (F n))‖) atTop (𝓝 0) →
    Tendsto (fun n => detect (characters n) (left n)) atTop (𝓝 envelope) →
    Tendsto (fun n => Complex.normSq (raw n)) atTop
      (𝓝 (4*Real.cos (phase/2)^2*Complex.normSq envelope)) := by
  dsimp only
  intro hprop htranslate hwall henvelope
  let F := fun n => exitLine (s n) (c n) (line n) (samples n) (clock n)
  let raw := fun n => coarseRecord (s n) (c n) (events n) (weights n)
  let expected := fun n => (1+phasor phase)*detect (characters n) (onPatch patch (F n))
  let translateError := fun n =>
    ‖detect (characters n) (fun g => (if g-d ∈ patch then F n g else 0)-
      translate d (onPatch patch (F n)) g)‖
  let outsideError := fun n => ‖detect (characters n) (remainderPatch patch d (F n))‖
  have hexit :
      Tendsto (fun n => detect (characters n) (F n)-expected n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => translateError n+outsideError n)
    · intro n
      have h := raw_aperture_bound (characters n) (F n) patch d hd
      dsimp only at h
      simpa only [hp n, expected, translateError, outsideError] using h
    · simpa only [add_zero, translateError, outsideError] using htranslate.add hwall
  have hcombined := (hprop.add hexit).add
    ((tendsto_const_nhds (x := 1+phasor phase)).mul henvelope)
  have hsum (n : ℕ) : (raw n-detect (characters n) (F n)) +
      (detect (characters n) (F n)-expected n)+expected n = raw n := by ring
  have ht : Tendsto raw atTop (𝓝 ((1+phasor phase)*envelope)) := by
    change Tendsto (fun n => (raw n-detect (characters n) (F n)) +
      (detect (characters n) (F n)-expected n)+expected n) atTop _ at hcombined
    simpa only [hsum, zero_add] using hcombined
  simpa only [Function.comp_def, raw, Complex.normSq_mul, reinforcement_factor] using
    (Complex.continuous_normSq.tendsto _).comp ht

/-- The screen convergence handoff takes an exterior propagation estimate
from the same run. The projected phase is prescribed only in the optical
comparison, and the live aperture/transport discrepancy is explicit. -/
theorem raw_power_limit (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ)
    (events : ℕ → Finset (ℕ × Point)) (w read : ℕ → ℕ × Point → ℂ)
    (envelope : ℂ) (phase W : ℝ) (err : ℕ → ℝ)
    (he0 : ∀ n, 0 ≤ err n)
    (hw : ∀ n, (∑ e ∈ events n, ‖w n e‖) ≤ W)
    (hs : ∀ n e, e ∈ events n →
      ‖(FixedScaleWall.flight (s n) (c n) (e.1+1) e.2).signal-read n e‖ ≤ err n)
    (hlimit : Tendsto err atTop (𝓝 0))
    (hout : Tendsto (fun n => referenceRecord (events n) (w n) (read n)) atTop
      (𝓝 ((1+phasor phase)*envelope))) :
    Tendsto (fun n => Complex.normSq (coarseRecord (s n) (c n) (events n) (w n))) atTop
      (𝓝 (4*Real.cos (phase/2)^2*Complex.normSq envelope)) := by
  have hd : Tendsto
      (fun n => coarseRecord (s n) (c n) (events n) (w n)-referenceRecord (events n) (w n) (read n))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n =>
      (coarse_record_error _ _ _ _ _ _ (hs n)).trans
        (mul_le_mul_of_nonneg_right (hw n) (he0 n)))
    simpa using (tendsto_const_nhds (x := W)).mul hlimit
  have hb := hd.add hout
  simp only [sub_add_cancel, zero_add] at hb
  have hp := (Complex.continuous_normSq.tendsto _).comp hb
  simpa only [Function.comp_def, Complex.normSq_mul, reinforcement_factor] using hp

end
end YoungInterference.FixedScaleScreen
