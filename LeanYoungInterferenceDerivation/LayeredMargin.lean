/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredAdjoint

/-! # Signed power margins on the same illuminated history -/
namespace YoungInterference.LayeredMargins

open LayeredWall
open scoped ComplexConjugate

noncomputable section

def margin (k : ℝ) (a d : ℂ) : ℝ := k * Complex.normSq a - Complex.normSq d

/-- One scalar receiver supplies the derivative of a power margin.
Its two terms observe different positions of one and the same field. -/
def linearMargin (k : ℝ) (a d da dd : ℂ) : ℝ :=
  2 * (k * (conj a * da).re - (conj d * dd).re)

theorem margin_error_exact (k : ℝ) (a d da dd : ℂ) :
    margin k (a+da) (d+dd) = margin k a d + linearMargin k a d da dd +
      k * Complex.normSq da - Complex.normSq dd := by
  simp only [margin, linearMargin, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- A lower bound on a joint error needs only the dark tone's squared
remainder. The positive receiver's squared remainder helps the margin. -/
theorem margin_survives (k : ℝ) (hk : 0 ≤ k) (a d qa qd : ℂ) (L R : ℝ)
    (hlin : -L ≤ linearMargin k qa qd (a-qa) (d-qd))
    (hd : Complex.normSq (d-qd) ≤ R)
    (hb : L+R < margin k qa qd) : 0 < margin k a d := by
  have he := margin_error_exact k qa qd (a-qa) (d-qd)
  rw [show qa+(a-qa) = a by abel, show qd+(d-qd) = d by abel] at he
  linarith [mul_nonneg hk (Complex.normSq_nonneg (a-qa))]

/-- The three comparisons are made on unsubtracted powers from one flight. -/
def RawDarkFringe : Prop :=
  Complex.normSq (bothTone 19) < Complex.normSq (bothTone 18) ∧
  Complex.normSq (bothTone 19) < Complex.normSq (bothTone 20) ∧
  Complex.normSq (bothTone 19) < Complex.normSq (bothTone 0)/50

theorem dark_from_signed_errors (q0 q18 q19 q20 : ℂ) (L0 L18 L20 R : ℝ)
    (hd : Complex.normSq (bothTone 19-q19) ≤ R)
    (h0 : -L0 ≤ linearMargin (1/50) q0 q19 (bothTone 0-q0) (bothTone 19-q19))
    (h18 : -L18 ≤ linearMargin 1 q18 q19 (bothTone 18-q18) (bothTone 19-q19))
    (h20 : -L20 ≤ linearMargin 1 q20 q19 (bothTone 20-q20) (bothTone 19-q19))
    (b0 : L0+R < margin (1/50) q0 q19)
    (b18 : L18+R < margin 1 q18 q19)
    (b20 : L20+R < margin 1 q20 q19) : RawDarkFringe := by
  have g0 := margin_survives (1/50) (by norm_num) _ _ _ _ _ _ h0 hd b0
  have g18 := margin_survives 1 (by norm_num) _ _ _ _ _ _ h18 hd b18
  have g20 := margin_survives 1 (by norm_num) _ _ _ _ _ _ h20 hd b20
  unfold margin at g0 g18 g20
  exact ⟨by linarith, by linarith, by linarith⟩

end

namespace FlightIncrement

section Algebra

variable {V : Type*} [AddCommGroup V]

/-- Changing coordinates to the actual layer increment preserves the
complete nonlinear force and the same two previous field layers. -/
theorem increment_update_equivalent (force : V → V) (a b c : V) :
    c = b + (b-a-force b) ↔ c-b = b-a-force b := by
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      c = b + (c-b) := by abel
      _ = _ := by rw [h]

end Algebra

private def mapCell (f : ℂ → ℂ) (q : SlitPlanar.Cell ℂ) : SlitPlanar.Cell ℂ :=
  ⟨f q.matter, f q.matterSide, f q.clock, f q.signal⟩

private def pairCells (f : ℂ → ℂ → ℂ)
    (q r : SlitPlanar.Cell ℂ) : SlitPlanar.Cell ℂ :=
  ⟨f q.matter r.matter, f q.matterSide r.matterSide, f q.clock r.clock, f q.signal r.signal⟩

/-- The increment computation adds the same complete force as the
native centered step. Its kick can be evaluated with the old slot set
to twice the current field because only the local inertial term uses it. -/
theorem native_increment_step (dt : ℝ) (old now : SlitSheet.Point → SlitPlanar.Cell ℂ)
    (x : SlitSheet.Point) :
    let kick := LayeredWall.step dt (fun y => mapCell (fun z => 2*z) (now y)) now x
    pairCells (·+·) (now x) (pairCells (·+·) (pairCells (·-·) (now x) (old x)) kick) =
      LayeredWall.step dt old now x := by
  simp only [LayeredWall.step, mapCell, pairCells]
  congr 1 <;> ring

/-- This is the independent absolute-value radius comparison, after
retaining a velocity coordinate. It is only a proposed error majorant. -/
def absoluteRadii (d a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, 0)
  | n+1 =>
    let z := absoluteRadii d a n
    let nextVelocity := z.2 + d*z.1
    (z.1+nextVelocity, nextVelocity)

/-- Even the velocity-coordinate absolute majorant still has an
exponential direction if every force residual is counted with a plus sign. -/
theorem absoluteRadii_growth (d a : ℝ) (hd : (1/20:ℝ) ≤ d) (ha : 0 ≤ a) (n : ℕ) :
    ((5/4:ℝ)^n * (a/4) ≤ (absoluteRadii d a (n+1)).1) ∧
    ((5/4:ℝ)^n * (a/20) ≤ (absoluteRadii d a (n+1)).2) := by
  have hd0 : 0 ≤ d := by linarith
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, absoluteRadii, zero_add]
    have hmul := mul_le_mul_of_nonneg_right hd ha
    constructor <;> linarith
  | succ n ih =>
    let x := (absoluteRadii d a (n+1)).1
    let v := (absoluteRadii d a (n+1)).2
    let t := (5/4:ℝ)^n
    have h₁ : t*(a/4) ≤ x := ih.1
    have h₂ : t*(a/20) ≤ v := ih.2
    have hx : 0 ≤ x := (by dsimp [t]; positivity : 0 ≤ t*(a/4)).trans h₁
    have hx' : (1/20:ℝ)*(t*(a/4)) ≤ d*x :=
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (mul_le_mul_of_nonneg_right hd hx)
    change (5/4:ℝ)^(n+1)*(a/4) ≤ x+(v+d*x) ∧
      (5/4:ℝ)^(n+1)*(a/20) ≤ v+d*x
    rw [pow_succ]
    change t*(5/4)*(a/4) ≤ x+(v+d*x) ∧ t*(5/4)*(a/20) ≤ v+d*x
    constructor <;> linarith only [h₁, h₂, hx']


/-- The occupied site's amplitude-22 matter stiffness already forces
the signless comparison coefficient above 1/20 at the actual step. -/
theorem occupied_matter_comparison_floor (r : ℝ) :
    (1/20:ℝ) ≤ (1/128:ℝ)^2*(3*22^2+r^2) := by
  nlinarith [sq_nonneg r]

set_option maxRecDepth 4096 in
/-- Even with the increment tracked, the signless radius becomes
wider than the raw receiver amplitude allowance long before arrival. -/
theorem absolute_budget_exceeds_allowance :
    (1/4000:ℝ) < (absoluteRadii (1/20) (1/2^53) 161).1 := by
  have hb : (5/4:ℝ)^160*((1/2^53:ℝ)/4) ≤ (absoluteRadii (1/20) (1/2^53) 161).1 :=
    (absoluteRadii_growth (1/20) (1/2^53) (by norm_num) (by positivity) 160).1
  have hc : (1/4000:ℝ) < (5/4:ℝ)^160*((1/2^53:ℝ)/4) := by norm_num
  exact hc.trans_le hb

end FlightIncrement

namespace RotatingMatter

/-- At a dark occupied cell, co-rotation removes the fast phase from
the principal on-site Ψ derivative. The scalar stiffness is derived
from the native local cubic, with the axial χ amplitude carried along. -/
theorem rotate_onsite_derivative (p r : ℝ) (turn z : ℂ)
    (hturn : Complex.normSq turn = 1) :
    ((p^2+r^2 : ℝ) : ℂ)*(turn*z) +
      ((2*((conj ((p : ℂ)*turn))*(turn*z)).re : ℝ) : ℂ)*((p : ℂ)*turn) =
    turn*(((p^2+r^2 : ℝ) : ℂ)*z + ((2*p^2*z.re : ℝ) : ℂ)) := by
  have hunit : conj turn * turn = 1 := by
    rw [mul_comm, Complex.mul_conj, hturn]
    norm_num
  have hpair : conj ((p : ℂ)*turn)*(turn*z) = (p : ℂ)*z := by
    rw [map_mul, Complex.conj_ofReal]
    calc
      ((p : ℂ)*conj turn)*(turn*z) = (p : ℂ)*(conj turn*turn)*z := by ring
      _ = _ := by rw [hunit, mul_one]
  rw [hpair]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  push_cast
  ring

/-- Real and imaginary parts of the co-rotating layer equation. The force
on the right includes every channel omitted from the principal block. -/
theorem rotating_component_equations (c s g : ℝ) (a b d f : ℂ)
    (h : (⟨c,s⟩ : ℂ)*d+(⟨c,-s⟩ : ℂ)*a-((2*c : ℝ) : ℂ)*b+
      ((g*b.re : ℝ) : ℂ) = f) :
    c*(d.re-2*b.re+a.re)-s*(d.im-a.im)+g*b.re = f.re ∧
    c*(d.im-2*b.im+a.im)+s*(d.re-a.re) = f.im := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at him
  constructor <;> linarith

/-- Angular increment of the principal matter block in co-rotating
coordinates. The transverse and neighbor forces remain explicit loads. -/
def phaseIncrement (c s x0 x1 y0 y1 : ℝ) : ℝ :=
  c*(y1-y0)+s*(x1+x0)

theorem forced_phase_balance (c s x0 x1 x2 y0 y1 y2 fy : ℝ)
    (h : c*(y2-2*y1+y0)+s*(x2-x0) = fy) :
    phaseIncrement c s x1 x2 y1 y2 - phaseIncrement c s x0 x1 y0 y1 = fy := by
  unfold phaseIncrement
  linear_combination h

theorem forced_radial_balance (c s g x0 x1 x2 y0 y1 y2 fx : ℝ)
    (hrot : c^2+s^2 = 1)
    (hx : c*(x2-2*x1+x0) - s*(y2-y0)+g*x1 = fx) :
    x2-2*x1+x0+(4*s^2+c*g)*x1 =
      c*fx+s*(phaseIncrement c s x1 x2 y1 y2+phaseIncrement c s x0 x1 y0 y1) := by
  unfold phaseIncrement
  linear_combination c*hx - (x2-2*x1+x0)*hrot

/-- Rotating the principal block can leave a neutral shear. These
coordinates have linear phase drift with a constant radial increment. -/
theorem local_neutral_shear (c s g x v : ℝ) (n : ℕ) (h : g*x = 2*s*v) :
    c*(x-2*x+x) - s*(((n:ℝ)+2)*v-(n:ℝ)*v)+g*x = 0 ∧
      c*(((n:ℝ)+2)*v-2*((n:ℝ)+1)*v+(n:ℝ)*v)+s*(x-x) = 0 := by
  constructor
  · linear_combination h
  · ring

end RotatingMatter
end YoungInterference.LayeredMargins
