/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ExteriorScreen

/-! # Source scaling at the fixed-distance raw Young receiver -/
namespace YoungInterference.ScreenSourceLimits

open ExteriorScreen SlitPlanar SlitSheet FixedScaleScreen
open scoped BigOperators ComplexConjugate Topology
open Filter

noncomputable section

/-- Test each drive against the same centered spring and raw detector.
The pitch squared compensates for the force written in measured units. -/
def measuredImpulse (s : FixedScaleWall.Factor) (mask : Layer) (f : Source)
    (e : ℕ × Point) (j : ℕ) : ℂ :=
  (((shift mask)^(e.1-(j+1))) (kick
    ((FixedScaleWall.spatialPitch s : ℂ)^2 • f j))).2 e.2

def measuredSource (s : FixedScaleWall.Factor) (f : Source) : Source :=
  fun j => ((FixedScaleWall.spatialPitch s : ℂ)^2)⁻¹ • f j

private theorem pitch_ne_zero (s : FixedScaleWall.Factor) :
    (FixedScaleWall.spatialPitch s : ℂ) ≠ 0 := by
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  exact_mod_cast (show FixedScaleWall.spatialPitch s ≠ 0 from div_ne_zero one_ne_zero h)

theorem measuredImpulse_unscales (s : FixedScaleWall.Factor) (mask : Layer) (f : Source)
    (e : ℕ × Point) (j : ℕ) :
    measuredImpulse s mask (measuredSource s f) e j =
      (((shift mask)^(e.1-(j+1))) (kick (f j))).2 e.2 := by
  unfold measuredImpulse measuredSource
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (pitch_ne_zero s)), one_smul]

/-- The exact response of a native source is its sum against the receiver,
with the source and its impulse written at the measured time scale. -/
theorem raw_drive_as_measured_impulses (s : FixedScaleWall.Factor) (y : ℤ)
    (mask : Layer) (f : Source) :
    driveRecord s y mask f =
      ∑ e ∈ detectorEvents s y, ∑ j ∈ Finset.range e.1,
        detectorWeight s y e * measuredImpulse s mask (measuredSource s f) e j := by
  unfold driveRecord referenceRecord
  apply Finset.sum_congr rfl
  intro e _
  simp only [response, causalSum, Prod.snd_sum, Finset.sum_apply, Finset.mul_sum,
    measuredImpulse_unscales]

/-- A sufficient vanishing criterion at the detector accounts for the
entire causal interval, including propagation and the actual aperture. -/
def receivedVariation (s : FixedScaleWall.Factor) (y : ℤ) (mask : Layer) (f : Source) : ℝ :=
  ∑ e ∈ detectorEvents s y, ∑ j ∈ Finset.range e.1,
    ‖detectorWeight s y e * measuredImpulse s mask (measuredSource s f) e j‖

theorem raw_drive_le_received_variation (s : FixedScaleWall.Factor) (y : ℤ)
    (mask : Layer) (f : Source) :
    ‖driveRecord s y mask f‖ ≤ receivedVariation s y mask f := by
  rw [raw_drive_as_measured_impulses]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

theorem raw_drive_vanishes_of_received_variation (s : ℕ → FixedScaleWall.Factor)
    (y cut : ℤ) (f : ℕ → Source)
    (h : Tendsto (fun n => receivedVariation (s n) y (depthMask (s n) cut) (f n))
      atTop (𝓝 0)) :
    Tendsto (fun n => driveRecord (s n) y (depthMask (s n) cut) (f n))
      atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => raw_drive_le_received_variation (s n) y _ (f n)) h

/-- The three native loads have different scalings. In particular the
fifth power of the total χ density defect acts on the transverse
signal and the area term uses a correlation before any averaging. -/
theorem measured_bulk_force_norms (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (cut : ℤ) (n : ℕ) (x : Point) (hx : depthMask s cut x = 1) :
    let q := liveLayer s c (n+1)
    let mask := depthMask s cut
    let pitch := FixedScaleWall.spatialPitch s
    ‖measuredSource s (matterSource mask s c) n x‖ =
      (LayeredWellProduct.density (q x).matter (q x).matterSide)*‖(q x).signal‖/pitch^2 ∧
    ‖measuredSource s (wellSource mask s c) n x‖ =
      (3/19^8)*|LayeredWellProduct.density (q x).clock (q x).signal-361|^5 *
        ‖(q x).signal‖/pitch^2 ∧
    ‖measuredSource s (areaSource mask s c) n x‖ =
      (2/361)*‖(q x).matter‖*‖bondLoad (area ∘ q) x‖/pitch^2 := by
  have he : 0 ≤ FixedScaleWall.spatialPitch s := by
    unfold FixedScaleWall.spatialPitch
    positivity
  have hd (a b : ℂ) : 0 ≤ LayeredWellProduct.density a b :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  dsimp only
  simp only [measuredSource, matterSource, wellSource, areaSource, Pi.smul_apply,
    smul_eq_mul, restricted, hx, one_mul, matterLoad, wellLoad, areaLoad,
    LayeredWellProduct.well, norm_mul, norm_neg, norm_inv, norm_pow,
    norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg he, abs_of_nonneg (hd _ _),
    Complex.norm_ofNat]
  norm_num
  constructor
  · ring
  constructor <;> ring

/-- The defect in squared total χ density must be controlled even when
the axial component is close to its vacuum value. -/
theorem well_load_with_vacuum_axial (q : Point → Cell ℂ) (x : Point)
    (hclock : Complex.normSq (q x).clock = 361) :
    wellLoad q x = -(3/19^8 : ℂ)*((Complex.normSq (q x).signal : ℝ) : ℂ)^5*(q x).signal := by
  simp only [wellLoad, LayeredWellProduct.well, LayeredWellProduct.density, hclock]
  push_cast
  ring

/-- A zero local Ψ history can gain matter from the exact area load of
surrounding cubes. This rules out dropping exterior matter by locality
alone. It does not assume that a particular raw detector sees it. -/
theorem matter_born_from_area (old now : Point → Cell ℂ) (x : Point)
    (hp0 : (old x).matter = 0) (hb0 : (old x).matterSide = 0)
    (hp1 : (now x).matter = 0) (hb1 : (now x).matterSide = 0) :
    let q := LayeredWall.step LayeredWall.h old now x
    let r := LayeredWellProduct.density (now x).clock (now x).signal
    LayeredWellProduct.density q.matter q.matterSide =
      (2*LayeredWall.h^2/361)^2*r*Complex.normSq (bondLoad (area ∘ now) x) := by
  simp only [LayeredWall.step, hp0, hb0, hp1, hb1, mul_zero, sub_zero, zero_sub,
    LayeredWellProduct.density, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_div, Complex.normSq_conj]
  norm_num [LayeredWall.h, Complex.normSq_apply]
  ring

/-- At an illuminated exterior point, a fixed lower bound on the
total χ density defect forces the measured restoring load to grow with
refinement. This is a local statement before phase-sensitive reception. -/
theorem measured_well_load_lower (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (cut : ℤ) (n : ℕ) (x : Point) (hx : depthMask s cut x = 1)
    (δ a : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hdefect : δ ≤ |LayeredWellProduct.density (liveLayer s c (n+1) x).clock
      (liveLayer s c (n+1) x).signal-361|)
    (hsignal : a ≤ ‖(liveLayer s c (n+1) x).signal‖) :
    (3/19^8)*δ^5*a/(FixedScaleWall.spatialPitch s)^2 ≤
      ‖measuredSource s (wellSource (depthMask s cut) s c) n x‖ := by
  rw [(measured_bulk_force_norms s c cut n x hx).2.1]
  gcongr

/-- Local tangential χ acceleration. The site potential, including the
matter-density load, cancels from the tangential equation without
freezing either χ component or averaging the fields separately. -/
theorem native_chi_tangential_step (old now : Point → Cell ℂ) (x : Point) :
    let c := (now x).clock
    let v := (now x).signal
    let q := LayeredWall.step LayeredWall.h old now x
    let G := bondLoad (area ∘ now) x
    c*(q.signal-2*v+(old x).signal)-v*(q.clock-2*c+(old x).clock) =
      (LayeredWall.h : ℂ)^2 *
        (-2*(c*bondLoad (Cell.signal ∘ now) x-v*bondLoad (Cell.clock ∘ now) x) +
          2*(c*conj (now x).matter+v*conj (now x).matterSide)*G/361) := by
  dsimp only
  simp only [LayeredWall.step]
  ring

/-- The common local coefficient is fixed by the radial component of
the same step. Together with the tangential equation this permits a
limit argument in density and phase, without assuming the well vanishes. -/
theorem native_chi_radial_step (old now : Point → Cell ℂ) (x : Point) :
    let c := (now x).clock
    let v := (now x).signal
    let q := LayeredWall.step LayeredWall.h old now x
    let r := LayeredWellProduct.density c v
    let m := LayeredWellProduct.density (now x).matter (now x).matterSide
    let G := bondLoad (area ∘ now) x
    (conj c*(q.clock-2*c+(old x).clock)+conj v*(q.signal-2*v+(old x).signal)).re =
      LayeredWall.h^2 *
        (-(m+LayeredWellProduct.well r)*r -
          2*(conj c*bondLoad (Cell.clock ∘ now) x+
            conj v*bondLoad (Cell.signal ∘ now) x).re +
          (2*(conj v*conj (now x).matter-conj c*conj (now x).matterSide)*G/361).re) := by
  let c := (now x).clock
  let v := (now x).signal
  let r := LayeredWellProduct.density c v
  let m := LayeredWellProduct.density (now x).matter (now x).matterSide
  let L := conj c*bondLoad (Cell.clock ∘ now) x+conj v*bondLoad (Cell.signal ∘ now) x
  let D := 2*(conj v*conj (now x).matter-conj c*conj (now x).matterSide)*
    bondLoad (area ∘ now) x/361
  let q := LayeredWall.step LayeredWall.h old now x
  change (conj c*(q.clock-2*c+(old x).clock)+conj v*(q.signal-2*v+(old x).signal)).re =
    LayeredWall.h^2 * (-(m+LayeredWellProduct.well r)*r-2*L.re+D.re)
  have hcomplex : conj c*(q.clock-2*c+(old x).clock)+conj v*(q.signal-2*v+(old x).signal) =
      (LayeredWall.h : ℂ)^2 *
        (-((m+LayeredWellProduct.well r : ℝ) : ℂ)*(r : ℂ)-2*L+D) := by
    dsimp [q, L, D, c, v, r, m, LayeredWall.step, LayeredWellProduct.density,
      LayeredWellProduct.well]
    push_cast
    simp only [← Complex.mul_conj]
    ring
  rw [hcomplex]
  norm_num [Complex.mul_re, Complex.sub_re, Complex.add_re, LayeredWall.h]

def chiDensity (q : Cell ℂ) : ℝ :=
  LayeredWellProduct.density q.clock q.signal

def chiIncrement (a b : Cell ℂ) : ℝ :=
  LayeredWellProduct.density (a.clock-b.clock) (a.signal-b.signal)

def chiBondStrain (q : Point → Cell ℂ) (x : Point) : ℝ :=
  let diff := fun a b => chiIncrement (q (move x a b)) (q x)
  4*(diff (-1) 0+diff 1 0+diff 0 (-1)+diff 0 1)+
    (diff (-1) (-1)+diff (-1) 1+diff 1 (-1)+diff 1 1)

theorem chi_density_bond_rule (q : Point → Cell ℂ) (x : Point) :
    2*(conj (q x).clock*bondLoad (Cell.clock ∘ q) x+
      conj (q x).signal*bondLoad (Cell.signal ∘ q) x).re =
      bondLoad (chiDensity ∘ q) x+chiBondStrain q x := by
  simp only [bondLoad, Function.comp_apply, chiDensity, chiBondStrain, chiIncrement,
    LayeredWellProduct.density, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

theorem chi_density_time_rule (a b d : Cell ℂ) :
    chiDensity d-2*chiDensity b+chiDensity a =
      2*(conj b.clock*(d.clock-2*b.clock+a.clock)+
        conj b.signal*(d.signal-2*b.signal+a.signal)).re +
      chiIncrement d b+chiIncrement a b := by
  simp only [chiDensity, chiIncrement, LayeredWellProduct.density, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-- The restoring coefficient enters the exact density balance with the
temporal and spatial squared increments. A flat or slowly varying
coarse density alone therefore does not establish a zero restoring drive. -/
theorem native_chi_density_step (old now : Point → Cell ℂ) (x : Point) :
    let q := LayeredWall.step LayeredWall.h old now x
    let c := (now x).clock
    let v := (now x).signal
    let r := chiDensity (now x)
    let m := LayeredWellProduct.density (now x).matter (now x).matterSide
    let G := bondLoad (area ∘ now) x
    chiDensity q-2*r+chiDensity (old x)+
      2*LayeredWall.h^2*bondLoad (chiDensity ∘ now) x =
      chiIncrement q (now x)+chiIncrement (old x) (now x) -
        2*LayeredWall.h^2*(chiBondStrain now x+
          (m+LayeredWellProduct.well r)*r -
          (2*(conj v*conj (now x).matter-conj c*conj (now x).matterSide)*G/361).re) := by
  dsimp only
  rw [chi_density_time_rule, native_chi_radial_step]
  have hb := chi_density_bond_rule now x
  simp only [chiDensity] at *
  linear_combination -2*LayeredWall.h^2*hb

end
end YoungInterference.ScreenSourceLimits
