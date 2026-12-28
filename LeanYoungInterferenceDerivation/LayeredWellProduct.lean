/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredAdjoint

/-! # Quadratic error of the native χ well acting on the complex field -/
namespace YoungInterference.LayeredWellProduct

open ReceiverAdjoint
open scoped ComplexConjugate

noncomputable section

def density (u v : ℂ) : ℝ := Complex.normSq u + Complex.normSq v

def deltaDensity (u v du dv : ℂ) : ℝ := 2*((conj u*du).re+(conj v*dv).re)

def well (r : ℝ) : ℝ := 3*(r-361)^5/19^8

def wellSlope (r : ℝ) : ℝ := 15*(r-361)^4/19^8

theorem density_exact (u v du dv : ℂ) :
    density (u+du) (v+dv) =
      density u v + deltaDensity u v du dv + density du dv := by
  simp only [density, deltaDensity, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem mul_re_le (a b : ℂ) : |(conj a*b).re| ≤ ‖a‖*‖b‖ := by
  simpa [norm_mul] using Complex.abs_re_le_norm (conj a*b)

theorem deltaDensity_bound (u v du dv : ℂ) (e : ℝ)
    (hu : ‖u‖ ≤ 19) (hv : ‖v‖ ≤ 1) (hdu : ‖du‖ ≤ e) (hdv : ‖dv‖ ≤ e) :
    |deltaDensity u v du dv| ≤ 40*e := by
  unfold deltaDensity
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hu' := (mul_re_le u du).trans (mul_le_mul hu hdu (norm_nonneg _) (by norm_num))
  have hv' := (mul_re_le v dv).trans (mul_le_mul hv hdv (norm_nonneg _) (by norm_num))
  linarith [abs_add_le ((conj u*du).re) ((conj v*dv).re)]

theorem wellSlope_bound (r : ℝ) (hr : |r-361| ≤ 361) : |wellSlope r| ≤ 15 := by
  unfold wellSlope
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 15),
    abs_pow, abs_of_pos (by positivity : (0:ℝ) < 19^8)]
  have h := pow_le_pow_left₀ (abs_nonneg (r-361)) hr 4
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 19^8)).2
  norm_num at h ⊢
  linarith

/-- The squared-density remainder remains usable after it is multiplied
by either complex χ component. The α parameter is the bound on that
component of the reference layer. -/
theorem well_product_remainder (u v du dv w dw : ℂ) (e α : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1/100)
    (hu : ‖u‖ ≤ 19) (hv : ‖v‖ ≤ 1) (hdu : ‖du‖ ≤ e) (hdv : ‖dv‖ ≤ e)
    (hw : ‖w‖ ≤ α) (hdw : ‖dw‖ ≤ e)
    (hr : |density u v-361| ≤ 361)
    (hr' : |density (u+du) (v+dv)-361| ≤ 361) :
    let old := density u v
    let new := density (u+du) (v+dv)
    let d := deltaDensity u v du dv
    ‖(well new : ℂ)*(w+dw) - (well old : ℂ)*w -
      ((well old : ℂ)*dw + ((wellSlope old*d : ℝ) : ℂ)*w)‖ ≤ (170*α+602)*e^2 := by
  dsimp only
  let r := density u v
  let r' := density (u+du) (v+dv)
  let d := deltaDensity u v du dv
  let q := density du dv
  have hd := deltaDensity_bound u v du dv e hu hv hdu hdv
  have hq0 : 0 ≤ q :=
    add_nonneg (Complex.normSq_nonneg du) (Complex.normSq_nonneg dv)
  have hq : q ≤ 2*e^2 := by
    unfold q density
    simp only [Complex.normSq_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg du) hdu 2, pow_le_pow_left₀ (norm_nonneg dv) hdv 2]
  have he2 : e^2 ≤ e/100 := by nlinarith [mul_nonneg he (sub_nonneg.mpr he')]
  have hs : r'-r = d+q := by
    dsimp [r', r, d, q]
    rw [density_exact]
    ring
  have hshift : |r'-r| ≤ 41*e := by
    rw [hs]
    have h := abs_add_le d q
    rw [abs_of_nonneg hq0] at h
    linarith
  have hsq : (r'-r)^2 ≤ (41*e)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (r'-r)) hshift 2
  have hW := wellSlope_bound r hr
  have hR : |well r'-well r-wellSlope r*(r'-r)| ≤ (30/361)*(r'-r)^2 :=
    well_density_remainder r' r hr' hr
  let residual := well r'-well r-wellSlope r*d
  have hres : |residual| ≤ 170*e^2 := by
    have heq : residual = (well r'-well r-wellSlope r*(r'-r))+wellSlope r*q := by
      unfold residual
      rw [hs]
      ring
    have hqterm : |wellSlope r*q| ≤ 30*e^2 := by
      rw [abs_mul, abs_of_nonneg hq0]
      nlinarith [mul_le_mul hW hq hq0 (by norm_num : (0:ℝ) ≤ 15)]
    rw [heq]
    have h := (abs_add_le _ _).trans (add_le_add hR hqterm)
    nlinarith
  have hdwell : |well r'-well r| ≤ 602*e := by
    have heq : well r'-well r = residual + wellSlope r*d := by unfold residual; ring
    rw [heq]
    have hterm : |wellSlope r*d| ≤ 600*e := by
      rw [abs_mul]
      nlinarith [mul_le_mul hW hd (abs_nonneg d) (by norm_num : (0:ℝ) ≤ 15)]
    linarith [(abs_add_le _ _).trans (add_le_add hres hterm)]
  change ‖(well r' : ℂ)*(w+dw) - (well r : ℂ)*w -
    ((well r : ℂ)*dw + ((wellSlope r*d : ℝ) : ℂ)*w)‖ ≤ _
  have heq : (well r' : ℂ)*(w+dw) - (well r : ℂ)*w -
    ((well r : ℂ)*dw + ((wellSlope r*d : ℝ) : ℂ)*w) =
      (residual : ℂ)*w + ((well r'-well r : ℝ) : ℂ)*dw := by
    unfold residual
    push_cast
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have ha := mul_le_mul hres hw (norm_nonneg w) (by positivity)
  have hb := mul_le_mul hdwell hdw (norm_nonneg dw) (by positivity)
  nlinarith

end
end YoungInterference.LayeredWellProduct
