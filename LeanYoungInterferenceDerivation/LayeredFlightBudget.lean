/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredWellProduct
import LeanYoungInterferenceDerivation.LayeredMargin

/-! # Error bounds for the complete illuminated V3.7 sheet -/
namespace YoungInterference.LayeredFlightBudget

open SlitPlanar SlitSheet
open scoped ComplexConjugate

noncomputable section

private theorem sub_add_le {a b c d : ℂ} {A B : ℝ}
    (ha : ‖a-b‖ ≤ A) (hb : ‖c-d‖ ≤ B) :
    ‖(a+c)-(b+d)‖ ≤ A+B := by
  rw [show (a+c)-(b+d) = (a-b)+(c-d) by ring]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

private theorem sub_sub_le {a b c d : ℂ} {A B : ℝ}
    (ha : ‖a-b‖ ≤ A) (hb : ‖c-d‖ ≤ B) :
    ‖(a-c)-(b-d)‖ ≤ A+B := by
  rw [show (a-c)-(b-d) = (a-b)-(c-d) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

private theorem prod_diff {a b c d : ℂ} {A D E F : ℝ}
    (ha : ‖a‖ ≤ A) (hd : ‖d‖ ≤ D) (he : ‖a-b‖ ≤ E) (hf : ‖c-d‖ ≤ F) :
    ‖a*c-b*d‖ ≤ A*F+D*E := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm D E]
  exact add_le_add (mul_le_mul ha hf (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul he hd (norm_nonneg _) ((norm_nonneg _).trans he))

private theorem real_prod_diff {a b : ℝ} {c d : ℂ} {A D E F : ℝ}
    (ha : |a| ≤ A) (hd : ‖d‖ ≤ D) (he : |a-b| ≤ E) (hf : ‖c-d‖ ≤ F) :
    ‖(a : ℂ)*c-(b : ℂ)*d‖ ≤ A*F+D*E := by
  apply prod_diff (a := (a : ℂ)) (b := (b : ℂ)) (c := c) (d := d) _ hd _ hf
  · simpa using ha
  · simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he

private theorem normSq_diff {a b : ℂ} {e cap : ℝ}
    (ha : ‖a‖ ≤ cap) (hb : ‖b‖ ≤ cap) (he : ‖a-b‖ ≤ e) :
    |Complex.normSq a-Complex.normSq b| ≤ (2*cap)*e := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    show ‖a‖^2-‖b‖^2 = (‖a‖+‖b‖)*(‖a‖-‖b‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans he)
    (abs_nonneg _) (by linarith [norm_nonneg a])

private theorem bond_bound {f : Point → ℂ} {e : ℝ}
    (_he : 0 ≤ e) (hf : ∀ x, ‖f x‖ ≤ e) (x : Point) :
    ‖bondLoad f x‖ ≤ 40*e := by
  unfold bondLoad
  have hsum (a b c d : ℂ) (ha : ‖a‖ ≤ e) (hb : ‖b‖ ≤ e)
      (hc : ‖c‖ ≤ e) (hd : ‖d‖ ≤ e) : ‖a+b+c+d‖ ≤ 4*e := by
    linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d]
  have ha := hsum _ _ _ _ (hf (move x (-1) 0)) (hf (move x 1 0))
    (hf (move x 0 (-1))) (hf (move x 0 1))
  have hb := hsum _ _ _ _ (hf (move x (-1) (-1))) (hf (move x (-1) 1))
    (hf (move x 1 (-1))) (hf (move x 1 1))
  have hu := norm_sub_le (20*f x)
    (4*(f (move x (-1) 0)+f (move x 1 0)+f (move x 0 (-1))+f (move x 0 1)))
  have hv := norm_sub_le
    (20*f x-4*(f (move x (-1) 0)+f (move x 1 0)+f (move x 0 (-1))+f (move x 0 1)))
    (f (move x (-1) (-1))+f (move x (-1) 1)+f (move x 1 (-1))+f (move x 1 1))
  rw [norm_mul, norm_mul] at hu
  norm_num at hu
  linarith [hf x]

/-- This bound includes the diagonal neighbors, with their exact C19 weights. -/
theorem bond_error {f g : Point → ℂ} {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ x, ‖f x-g x‖ ≤ e) (x : Point) :
    ‖bondLoad f x-bondLoad g x‖ ≤ 40*e := by
  rw [show bondLoad f x-bondLoad g x = bondLoad (fun y => f y-g y) x by
    unfold bondLoad
    ring]
  exact bond_bound he hf x

private theorem well_diff (r s : ℝ) (hr : |r-361| ≤ 312) (hs : |s-361| ≤ 312) :
    |LayeredWellProduct.well r-LayeredWellProduct.well s| ≤ 9*|r-s| := by
  let x := r-361
  let y := s-361
  have hx : |x| ≤ 312 := hr
  have hy : |y| ≤ 312 := hs
  have hm (i j : ℕ) : |x^i*y^j| ≤ (312:ℝ)^i*312^j := by
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by positivity)
  have hp : |x^4+x^3*y+x^2*y^2+x*y^3+y^4| ≤ 5*312^4 := by
    have h₁ := hm 4 0
    have h₂ := hm 3 1
    have h₃ := hm 2 2
    have h₄ := hm 1 3
    have h₅ := hm 0 4
    norm_num only [pow_zero, pow_one, mul_one, one_mul] at h₁ h₂ h₃ h₄ h₅
    linarith only [h₁, h₂, h₃, h₄, h₅, abs_add_le (x^4) (x^3*y),
      abs_add_le (x^4+x^3*y) (x^2*y^2), abs_add_le (x^4+x^3*y+x^2*y^2) (x*y^3),
      abs_add_le (x^4+x^3*y+x^2*y^2+x*y^3) (y^4)]
  rw [show LayeredWellProduct.well r-LayeredWellProduct.well s =
      ((3:ℝ)/19^8)*((r-s)*(x^4+x^3*y+x^2*y^2+x*y^3+y^4)) by
    dsimp [LayeredWellProduct.well, x, y]
    ring]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/19^8)]
  calc
    _ ≤ (3/19^8)*(|r-s| * (5*312^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) (by positivity)
    _ ≤ _ := by nlinarith only [abs_nonneg (r-s)]

private theorem well_bound (r : ℝ) (hr : |r-361| ≤ 312) :
    |LayeredWellProduct.well r| ≤ 550 := by
  unfold LayeredWellProduct.well
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    abs_of_pos (by positivity : (0:ℝ) < 19^8)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 19^8)).2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hr 5
  norm_num at hb ⊢
  linarith

def fields (q : Cell ℂ) : Fin 4 → ℂ :=
  ![q.matter, q.matterSide, q.clock, q.signal]

def caps (q : Cell ℂ) : Prop :=
  ‖q.matter‖ ≤ 23 ∧ ‖q.matterSide‖ ≤ 1 ∧
    ‖q.clock‖ ≤ 19 ∧ ‖q.signal‖ ≤ 1 ∧ 7 ≤ ‖q.clock‖

def force (q : Point → Cell ℂ) (x : Point) : Fin 4 → ℂ :=
  let a := q x
  let r := LayeredWellProduct.density a.clock a.signal
  let m := LayeredWellProduct.density a.matter a.matterSide
  let g := bondLoad (area ∘ q) x
  let s : ℂ := ((m+r : ℝ) : ℂ)
  let k : ℂ := ((m+LayeredWellProduct.well r : ℝ) : ℂ)
  ![s*a.matter-2*conj a.signal*g/361, s*a.matterSide+2*conj a.clock*g/361,
    k*a.clock+2*bondLoad (Cell.clock ∘ q) x+2*conj a.matterSide*g/361,
    k*a.signal+2*bondLoad (Cell.signal ∘ q) x-2*conj a.matter*g/361]

/-- Each component is computed by the existing exact V3.7 update. -/
theorem exact_force_step (a b : Point → Cell ℂ) (x : Point) (i : Fin 4) :
    fields (LayeredWall.step LayeredWall.h a b x) i =
      2*fields (b x) i-fields (a x) i-(1/16384 : ℂ)*force b x i := by
  fin_cases i <;>
    norm_num [fields, LayeredWall.step, LayeredWall.h, force, LayeredWellProduct.density,
      LayeredWellProduct.well, Complex.ofReal_add, Complex.ofReal_div]

private theorem density_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    LayeredWellProduct.density a b ≤ A^2+B^2 := by
  unfold LayeredWellProduct.density
  simp only [Complex.normSq_eq_norm_sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)

private theorem bounded_density {a b : ℂ} (ha : ‖a‖ ≤ 19) (hb : ‖b‖ ≤ 1)
    (hl : 7 ≤ ‖a‖) : |LayeredWellProduct.density a b-361| ≤ 312 := by
  have ht := density_le ha hb
  have hl' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hl 2
  have hsq := Complex.normSq_nonneg b
  rw [abs_le]
  unfold LayeredWellProduct.density at *
  rw [Complex.normSq_eq_norm_sq a] at ht ⊢
  norm_num at ht hl'
  constructor <;> linarith

private theorem real_add_abs (a b : ℝ) {A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem times_area {a b g h : ℂ} {M E : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖a-b‖ ≤ E) (hg : ‖g-h‖ ≤ 1760*E) (hh : ‖h‖ ≤ 1680) :
    ‖2*conj a*g/361 - 2*conj b*h/361‖ ≤ (2/361)*(1760*M+1680)*E := by
  have hp := prod_diff (a := conj a) (b := conj b) (c := g) (d := h)
    (by simpa using ha) hh (by simpa [← map_sub] using hb) hg
  rw [show 2*conj a*g/361 - 2*conj b*h/361 =
      ((2:ℂ)/361)*(conj a*g-conj b*h) by ring]
  rw [norm_mul, norm_div]
  norm_num
  exact (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2/361)).trans_eq (by ring)

/-- Uniform force sensitivity for two complete sheets inside the stated
caps. This includes both reciprocal area forces and both χ springs. -/
theorem full_force_error (u q : Point → Cell ℂ) (e : ℝ) (he : 0 ≤ e)
    (hu : ∀ x, caps (u x)) (hq : ∀ x, caps (q x))
    (herr : ∀ x i, ‖fields (u x) i-fields (q x) i‖ ≤ e) (x : Point) (i : Fin 4) :
    ‖force u x i-force q x i‖ ≤ 10000*e := by
  have heP (y : Point) : ‖(u y).matter-(q y).matter‖ ≤ e := herr y 0
  have heB (y : Point) : ‖(u y).matterSide-(q y).matterSide‖ ≤ e := herr y 1
  have heC (y : Point) : ‖(u y).clock-(q y).clock‖ ≤ e := herr y 2
  have heV (y : Point) : ‖(u y).signal-(q y).signal‖ ≤ e := herr y 3
  have harea (y : Point) : ‖area (u y)-area (q y)‖ ≤ 44*e := by
    obtain ⟨hp, hb, hc, hv, _⟩ := hu y
    obtain ⟨hp', hb', hc', hv', _⟩ := hq y
    have h₁ := prod_diff hc hb' (heC y) (heB y)
    have h₂ := prod_diff hv hp' (heV y) (heP y)
    exact (sub_sub_le h₁ h₂).trans_eq (by ring)
  have hqArea (y : Point) : ‖area (q y)‖ ≤ 42 := by
    obtain ⟨hp, hb, hc, hv, _⟩ := hq y
    unfold area
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul hc hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 19)
    have h₂ := mul_le_mul hv hp (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have hg := (bond_error (f := area ∘ u) (g := area ∘ q) (by positivity) harea x).trans_eq
    (show 40*(44*e) = 1760*e by ring)
  have hgq := (bond_bound (f := area ∘ q) (by norm_num) hqArea x).trans_eq
    (show (40:ℝ)*42 = 1680 by norm_num)
  obtain ⟨hp, hb, hc, hv, hmin⟩ := hu x
  obtain ⟨hp', hb', hc', hv', hmin'⟩ := hq x
  let m := LayeredWellProduct.density (u x).matter (u x).matterSide
  let m' := LayeredWellProduct.density (q x).matter (q x).matterSide
  let r := LayeredWellProduct.density (u x).clock (u x).signal
  let r' := LayeredWellProduct.density (q x).clock (q x).signal
  let w := LayeredWellProduct.well r
  let w' := LayeredWellProduct.well r'
  have hm : |m-m'| ≤ 48*e := by
    dsimp [m, m', LayeredWellProduct.density]
    rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
    exact (real_add_abs _ _ (normSq_diff hp hp' (heP x)) (normSq_diff hb hb' (heB x))).trans_eq
      (by ring)
  have hr : |r-r'| ≤ 40*e := by
    dsimp [r, r', LayeredWellProduct.density]
    rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
    exact (real_add_abs _ _ (normSq_diff hc hc' (heC x)) (normSq_diff hv hv' (heV x))).trans_eq
      (by ring)
  have hW : |w-w'| ≤ 360*e :=
    (well_diff r r' (bounded_density hc hv hmin) (bounded_density hc' hv' hmin')).trans
      (by linarith)
  have hW0 : |w| ≤ 550 := well_bound r (bounded_density hc hv hmin)
  have hm0 : |m| ≤ 530 := by
    rw [abs_of_nonneg (show 0 ≤ m from
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    exact (density_le hp hb).trans (by norm_num)
  have hr0 : |r| ≤ 362 := by
    rw [abs_of_nonneg (show 0 ≤ r from
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    exact (density_le hc hv).trans (by norm_num)
  have hs0 := (real_add_abs _ _ hm0 hr0).trans_eq (show (530:ℝ)+362 = 892 by norm_num)
  have hk0 := (real_add_abs _ _ hm0 hW0).trans_eq (show (530:ℝ)+550 = 1080 by norm_num)
  have hs : |(m+r)-(m'+r')| ≤ 88*e := by
    rw [show (m+r)-(m'+r') = (m-m')+(r-r') by ring]
    exact (real_add_abs _ _ hm hr).trans_eq (by ring)
  have hk : |(m+w)-(m'+w')| ≤ 408*e := by
    rw [show (m+w)-(m'+w') = (m-m')+(w-w') by ring]
    exact (real_add_abs _ _ hm hW).trans_eq (by ring)
  have hu0 := real_prod_diff hs0 hp' hs (heP x)
  have hu1 := real_prod_diff hs0 hb' hs (heB x)
  have hu2 := real_prod_diff hk0 hc' hk (heC x)
  have hu3 := real_prod_diff hk0 hv' hk (heV x)
  have hv0 := times_area hv (heV x) hg hgq
  have hv1 := times_area hc (heC x) hg hgq
  have hv2 := times_area hb (heB x) hg hgq
  have hv3 := times_area hp (heP x) hg hgq
  have spring (f g : Point → ℂ) (hf : ∀ y, ‖f y-g y‖ ≤ e) :
      ‖2*bondLoad f x-2*bondLoad g x‖ ≤ 80*e := by
    rw [← mul_sub, norm_mul]
    norm_num
    linarith [bond_error he hf x]
  have hcSpring := spring (Cell.clock ∘ u) (Cell.clock ∘ q) heC
  have hvSpring := spring (Cell.signal ∘ u) (Cell.signal ∘ q) heV
  fin_cases i
  · change _ ≤ _
    exact (sub_sub_le hu0 hv0).trans (by linarith)
  · change _ ≤ _
    exact (sub_add_le hu1 hv1).trans (by linarith)
  · change _ ≤ _
    exact (sub_add_le (sub_add_le hu2 hcSpring) hv2).trans (by linarith)
  · change _ ≤ _
    exact (sub_sub_le (sub_add_le hu3 hvSpring) hv3).trans (by linarith)

def safeCaps (q : Cell ℂ) : Prop :=
  ‖q.matter‖ ≤ 2299/100 ∧ ‖q.matterSide‖ ≤ 99/100 ∧
    ‖q.clock‖ ≤ 1899/100 ∧ ‖q.signal‖ ≤ 99/100 ∧ 701/100 ≤ ‖q.clock‖

theorem widened_caps (u q : Cell ℂ) (hq : safeCaps q)
    (hd : ∀ i, ‖fields u i-fields q i‖ ≤ 1/100) : caps u := by
  obtain ⟨hp, hb, hc, hv, hl⟩ := hq
  have bound (a b : ℂ) (h : ‖a-b‖ ≤ 1/100) : |‖a‖-‖b‖| ≤ 1/100 :=
    (abs_norm_sub_norm_le _ _).trans h
  have hp' : ‖u.matter-q.matter‖ ≤ 1/100 := hd 0
  have hb' : ‖u.matterSide-q.matterSide‖ ≤ 1/100 := hd 1
  have hc' : ‖u.clock-q.clock‖ ≤ 1/100 := hd 2
  have hv' : ‖u.signal-q.signal‖ ≤ 1/100 := hd 3
  exact ⟨by linarith [(abs_le.mp (bound _ _ hp')).2],
    by linarith [(abs_le.mp (bound _ _ hb')).2],
    by linarith [(abs_le.mp (bound _ _ hc')).2],
    by linarith [(abs_le.mp (bound _ _ hv')).2],
    by linarith [(abs_le.mp (bound _ _ hc')).1]⟩

abbrev History := ℕ → Point → Cell ℂ

def error (u q : History) (n : ℕ) (x : Point) (i : Fin 4) : ℂ :=
  fields (u n x) i-fields (q n x) i

def defect (q : History) (n : ℕ) (x : Point) (i : Fin 4) : ℂ :=
  fields (q (n+2) x) i-2*fields (q (n+1) x) i+fields (q n x) i+
    (1/16384 : ℂ)*force (q (n+1)) x i

def radius (e : ℝ) (n : ℕ) : ℝ := 40*e*(9/4)^n

def boundedLayer (u q : History) (n : ℕ) (a : ℝ) : Prop :=
  ∀ x i, ‖error u q (n+1) x i‖ ≤ a ∧
    ‖error u q (n+1) x i-error u q n x i‖ ≤ (3/5)*a

theorem propagate_layer (u q : History) (n : ℕ) (a e : ℝ)
    (he : 0 ≤ e) (ha : 40*e ≤ a) (hsmall : a ≤ 1/100)
    (hbounded : boundedLayer u q n a) (hcaps : ∀ x, safeCaps (q (n+1) x))
    (hexact : ∀ x, u (n+2) x = LayeredWall.step LayeredWall.h (u n) (u (n+1)) x)
    (hdefect : ∀ x i, ‖defect q n x i‖ ≤ e) :
    boundedLayer u q (n+1) ((9/4)*a) := by
  have h0 : 0 ≤ a := by linarith
  have hu (x : Point) : caps (u (n+1) x) :=
    widened_caps _ _ (hcaps x) (fun i => (hbounded x i).1.trans hsmall)
  have hq (x : Point) : caps (q (n+1) x) :=
    widened_caps _ _ (hcaps x) (by intro i; norm_num)
  intro x i
  have ht := full_force_error (u (n+1)) (q (n+1)) a h0 hu hq (fun y j => (hbounded y j).1) x i
  let kick := (1/16384 : ℂ)*(force (u (n+1)) x i-force (q (n+1)) x i)
  have hkick : ‖kick‖ ≤ (5/8)*a := by
    unfold kick
    rw [norm_mul, norm_div]
    norm_num
    linarith
  have hstep := exact_force_step (u n) (u (n+1)) x i
  rw [← hexact x] at hstep
  have hvel : error u q (n+2) x i-error u q (n+1) x i =
      (error u q (n+1) x i-error u q n x i)-kick-defect q n x i := by
    unfold error defect kick
    rw [hstep]
    ring
  have hinc : ‖error u q (n+2) x i-error u q (n+1) x i‖ ≤ (5/4)*a := by
    rw [hvel]
    have h₁ := norm_sub_le (error u q (n+1) x i-error u q n x i) kick
    have h₂ := norm_sub_le ((error u q (n+1) x i-error u q n x i)-kick) (defect q n x i)
    linarith [h₁, h₂, (hbounded x i).2, hkick, hdefect x i]
  have hpos : ‖error u q (n+2) x i‖ ≤ (9/4)*a := by
    have hadd := norm_add_le (error u q (n+1) x i)
      (error u q (n+2) x i-error u q (n+1) x i)
    rw [show ∀ a b : ℂ, a+(b-a) = b by intros; ring] at hadd
    linarith [(hbounded x i).1]
  exact ⟨hpos, by linarith⟩

theorem replay_enclosure (u q : History) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hsize : ∀ n ≤ N, radius e n ≤ 1/100)
    (hseed : boundedLayer u q 0 (40*e))
    (hcaps : ∀ n < N, ∀ x, safeCaps (q (n+1) x))
    (hexact : ∀ n < N, ∀ x, u (n+2) x = LayeredWall.step LayeredWall.h (u n) (u (n+1)) x)
    (hdefect : ∀ n < N, ∀ x i, ‖defect q n x i‖ ≤ e) :
    ∀ n ≤ N, boundedLayer u q n (radius e n) := by
  intro n
  induction n with
  | zero => simpa [radius] using fun _ : 0 ≤ N => hseed
  | succ n ih =>
    intro hn
    have hl : n < N := by omega
    have hs : 40*e ≤ radius e n := by
      unfold radius
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num) (n := n))
    have hstep := propagate_layer u q n (radius e n) e he hs (hsize n (by omega))
      (ih (by omega)) (hcaps n hl) (hexact n hl) (hdefect n hl)
    convert hstep using 1
    unfold radius
    rw [pow_succ]
    ring

/-- A worst-case precision budget for the same 7,015 updates.
This bounds propagation from the supplied initial and local defects. -/
theorem flight_budget_7015 {n : ℕ} (hn : n ≤ 7015) :
    radius (1/2^8400) n ≤ 1/2^53 := by
  have hbase : (9/4:ℝ)^16 ≤ 2^19 := by norm_num
  have hgrow : (9/4:ℝ)^n ≤ 2^8341 := calc
    _ ≤ (9/4:ℝ)^(16*439) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((9/4:ℝ)^16)^439 := pow_mul _ _ _
    _ ≤ ((2:ℝ)^19)^439 := pow_le_pow_left₀ (by positivity) hbase _
    _ = (2:ℝ)^8341 := (pow_mul _ _ _).symm
  calc
    radius (1/2^8400) n ≤ 40*(1/2^8400)*2^8341 :=
      mul_le_mul_of_nonneg_left hgrow (by positivity)
    _ = (40:ℝ)/2^59 := by
      rw [show (8400:ℕ) = 8341+59 by decide, pow_add]
      field_simp
    _ ≤ 1/2^53 := by norm_num

def exactHistory : History :=
  LayeredWall.flight true true (LayeredWall.equilibrium true true)

def replayTone (q : History) (y : ℤ) : ℂ :=
  LayeredWall.estimate y (fun n => (q (n+1) (y,170)).signal)

set_option maxRecDepth 12000 in
theorem replay_tone_error (q : History) (y : ℤ)
    (hseed : boundedLayer exactHistory q 0 (40*(1/2^8400)))
    (hcaps : ∀ n < 7015, ∀ x, safeCaps (q (n+1) x))
    (hdefect : ∀ n < 7015, ∀ x i, ‖defect q n x i‖ ≤ 1/2^8400) :
    ‖LayeredWall.bothTone y-replayTone q y‖ ≤ 1/1000000 := by
  have hhistory (n : ℕ) (x : Point) :
      exactHistory (n+2) x =
        LayeredWall.step LayeredWall.h (exactHistory n) (exactHistory (n+1)) x := rfl
  have hr := replay_enclosure exactHistory q 7015 (1/2^8400) (by positivity)
    (fun n hn => (flight_budget_7015 hn).trans (by norm_num))
    hseed hcaps (fun n _ x => hhistory n x) hdefect
  have hnter (n : ℕ) (hn : n ∈ Finset.range 7016) :
      ‖LayeredWall.samples true true (LayeredWall.equilibrium true true) y n-
          (q (n+1) (y,170)).signal‖ ≤ 1/2^53 := by
    have hn' : n ≤ 7015 := by have := Finset.mem_range.mp hn; omega
    exact ((hr n hn' (y,170) 3).1.trans (flight_budget_7015 hn'))
  have hs := LayeredWall.screen_enclosure true true (LayeredWall.equilibrium true true)
    y (fun n => (q (n+1) (y,170)).signal) (fun _ => 1/2^53) hnter
  refine hs.trans ?_
  have hwin (t : ℝ) : LayeredWall.window y t ≤ 1 := by
    unfold LayeredWall.window
    refine (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [sq_nonneg ((t-LayeredWall.arrival y)/7)]) zero_le_one) 2).trans_eq ?_
    norm_num
  calc
    _ ≤ LayeredWall.h * ∑ n ∈ Finset.range 7016, (1:ℝ)/2^53 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num [LayeredWall.h])
      apply Finset.sum_le_sum
      intro n _
      exact (mul_le_mul_of_nonneg_right (hwin _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num [LayeredWall.h]

/-- A complete replay receipt would discharge all premises of this theorem.
The raw outputs are from the same live both-open trajectory. -/
theorem raw_dark_of_replay (q : History)
    (hseed : boundedLayer exactHistory q 0 (40*(1/2^8400)))
    (hcaps : ∀ n < 7015, ∀ x, safeCaps (q (n+1) x))
    (hdefect : ∀ n < 7015, ∀ x i, ‖defect q n x i‖ ≤ 1/2^8400)
    (h0 : 681/10000 ≤ ‖replayTone q 0‖)
    (h18 : 1085/100000 ≤ ‖replayTone q 18‖)
    (h19 : ‖replayTone q 19‖ ≤ 925/100000)
    (h20 : 965/100000 ≤ ‖replayTone q 20‖) : LayeredMargins.RawDarkFringe := by
  have hdist (y : ℤ) :
      |‖LayeredWall.bothTone y‖-‖replayTone q y‖| ≤ 1/1000000 :=
    (abs_norm_sub_norm_le _ _).trans (replay_tone_error q y hseed hcaps hdefect)
  exact LayeredWall.raw_minimum_from_enclosures (by linarith [(abs_le.mp (hdist 0)).1])
    (by linarith [(abs_le.mp (hdist 19)).2])
    (by linarith [(abs_le.mp (hdist 18)).1]) (by linarith [(abs_le.mp (hdist 20)).1])

def roundedRatio (n d : ℤ) : ℤ := (2*n+d)/(2*d)

/-- Rounding ties upward gives a closed half-unit enclosure on either side. -/
theorem rounded_ratio_error (n d : ℤ) (hd : 0 < d) :
    |(n:ℝ)/(d:ℝ)-(roundedRatio n d:ℝ)| ≤ 1/2 := by
  let r := (2*n+d) % (2*d)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2*d := Int.emod_lt_of_pos _ (by omega)
  have hEq : r+2*d*roundedRatio n d = 2*n+d := Int.emod_add_mul_ediv _ _
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr0' : (0:ℝ) ≤ r := by exact_mod_cast hr0
  have hr1' : (r:ℝ) < 2*(d:ℝ) := by exact_mod_cast hr1
  have hEq' : (r:ℝ)+2*(d:ℝ)*(roundedRatio n d:ℝ) = 2*(n:ℝ)+(d:ℝ) := by exact_mod_cast hEq
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hd']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hd']
    linarith

theorem rounded_complex_error (a b d : ℤ) (hd : 0 < d) :
    let z : ℂ := ⟨(a:ℝ)/(d:ℝ), (b:ℝ)/(d:ℝ)⟩
    let q : ℂ := ⟨roundedRatio a d, roundedRatio b d⟩
    ‖z-q‖ ≤ 1 := by
  dsimp only
  have ha := rounded_ratio_error a d hd
  have hb := rounded_ratio_error b d hd
  have hRe := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hIm := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hRe hIm
  have hsq := Complex.normSq_eq_norm_sq
    (⟨(a:ℝ)/(d:ℝ), (b:ℝ)/(d:ℝ)⟩ - (⟨roundedRatio a d, roundedRatio b d⟩ : ℂ))
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two] at hsq hRe hIm
  nlinarith

/-- A signed integer kick rounded once per real coordinate supplies a
checked complex defect, provided the integer numerator represents the
exact native kick at the reference layer. -/
theorem rounded_kick_defect (q : History) (n : ℕ) (x : Point) (i : Fin 4)
    (s : ℝ) (hs : 0 < s) (a b d : ℤ) (hd : 0 < d)
    (hforce : (1/16384 : ℂ)*force (q (n+1)) x i =
      (⟨(a:ℝ)/(d:ℝ), (b:ℝ)/(d:ℝ)⟩ : ℂ)/(s:ℂ))
    (hnext : fields (q (n+2) x) i = 2*fields (q (n+1) x) i-fields (q n x) i-
      (⟨roundedRatio a d, roundedRatio b d⟩ : ℂ)/(s:ℂ)) :
    ‖defect q n x i‖ ≤ 1/s := by
  unfold defect
  rw [hforce, hnext]
  set z : ℂ := ⟨(a:ℝ)/(d:ℝ), (b:ℝ)/(d:ℝ)⟩
  set r : ℂ := ⟨roundedRatio a d, roundedRatio b d⟩
  have he : ‖z-r‖ ≤ 1 := rounded_complex_error a b d hd
  rw [show ∀ x y : ℂ, 2*y-x-r/(s:ℂ)-2*y+x+z/(s:ℂ) = (z-r)/(s:ℂ) by
    intro x y
    rw [sub_div]
    abel, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact div_le_div_of_nonneg_right he hs.le

end
end YoungInterference.LayeredFlightBudget
