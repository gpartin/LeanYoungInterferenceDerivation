/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LiveSlits
import Mathlib.Algebra.Order.Floor.Ring

/-! # Rational enclosures of the exact live wall -/

namespace YoungInterference.SlitWallCertificate

open SlitPlanar

private structure Ball where
  mid : ℚ
  rad : ℚ

private def Ball.Encloses (a : Ball) (x : ℚ) : Prop :=
  |x - a.mid| ≤ a.rad

private def Ball.point (x : ℚ) : Ball := ⟨x, 0⟩
private def Ball.add (a b : Ball) : Ball := ⟨a.mid + b.mid, a.rad + b.rad⟩
private def Ball.neg (a : Ball) : Ball := ⟨-a.mid, a.rad⟩
private def Ball.sub (a b : Ball) : Ball := a.add b.neg

private def Ball.mul (a b : Ball) : Ball :=
  ⟨a.mid * b.mid, |a.mid| * b.rad + |b.mid| * a.rad + a.rad * b.rad⟩

private def Ball.pow (a : Ball) : ℕ → Ball
  | 0 => .point 1
  | n+1 => (a.pow n).mul a

private def scale : ℚ := 10^48

/-- Round both coordinates outwards so that the certificate stays small as
the well repeatedly raises the field to high powers. -/
private def Ball.round (a : Ball) : Ball :=
  ⟨(⌊scale * a.mid⌋ : ℚ) / scale, ((⌈scale * a.rad⌉ : ℚ) + 1) / scale⟩

private theorem encl_point (x : ℚ) : (Ball.point x).Encloses x := by
  simp [Ball.Encloses, Ball.point]

private theorem encl_add {a b : Ball} {x y : ℚ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.add b).Encloses (x+y) := by
  unfold Ball.Encloses Ball.add at *
  rw [show x+y-(a.mid+b.mid) = (x-a.mid)+(y-b.mid) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem encl_neg {a : Ball} {x : ℚ} (hx : a.Encloses x) :
    a.neg.Encloses (-x) := by
  change |-x - -a.mid| ≤ a.rad
  rw [show -x - -a.mid = -(x-a.mid) by ring, abs_neg]
  exact hx

private theorem encl_sub {a b : Ball} {x y : ℚ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.sub b).Encloses (x-y) := by
  simpa [Ball.sub, sub_eq_add_neg] using encl_add hx (encl_neg hy)

set_option maxHeartbeats 1600000 in
private theorem encl_mul {a b : Ball} {x y : ℚ}
    (hx : a.Encloses x) (hy : b.Encloses y) : (a.mul b).Encloses (x*y) := by
  unfold Ball.Encloses Ball.mul at *
  rw [show x*y-a.mid*b.mid =
    (a.mid*(y-b.mid)+b.mid*(x-a.mid))+(x-a.mid)*(y-b.mid) by ring]
  calc
    _ ≤ |a.mid*(y-b.mid)+b.mid*(x-a.mid)| + |(x-a.mid)*(y-b.mid)| := abs_add_le _ _
    _ ≤ (|a.mid*(y-b.mid)| + |b.mid*(x-a.mid)|) + |(x-a.mid)*(y-b.mid)| :=
      add_le_add (abs_add_le (a.mid*(y-b.mid)) (b.mid*(x-a.mid))) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem encl_pow {a : Ball} {x : ℚ} (hx : a.Encloses x) (n : ℕ) :
    (a.pow n).Encloses (x^n) := by
  induction n with
  | zero => simpa [Ball.pow] using encl_point 1
  | succ n ih => simpa only [Ball.pow, pow_succ] using encl_mul ih hx

private theorem encl_round {a : Ball} {x : ℚ} (hx : a.Encloses x) :
    a.round.Encloses x := by
  have hs : 0 < scale := by norm_num [scale]
  set lo : ℚ := (⌊scale * a.mid⌋ : ℚ) / scale
  have hlow : lo ≤ a.mid := (div_le_iff₀ hs).2 (by simpa [mul_comm] using Int.floor_le (scale*a.mid))
  have hhigh : a.mid - lo ≤ 1 / scale := by
    rw [sub_le_iff_le_add, show 1 / scale + lo = ((⌊scale*a.mid⌋ : ℚ)+1)/scale by
      unfold lo; rw [add_div]; ring]
    apply (le_div_iff₀ hs).2
    simpa [mul_comm] using (Int.lt_floor_add_one (scale*a.mid)).le
  have hrad : a.rad ≤ (⌈scale*a.rad⌉ : ℚ)/scale :=
    (le_div_iff₀ hs).2 (by simpa [mul_comm] using Int.le_ceil (scale*a.rad))
  change |x-lo| ≤ ((⌈scale*a.rad⌉ : ℚ)+1)/scale
  rw [show x-lo = (x-a.mid)+(a.mid-lo) by ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hx.trans hrad) (by rwa [abs_of_nonneg (sub_nonneg.mpr hlow)]))

private def encloses (q : Cell Ball) (x : Cell ℚ) : Prop :=
  q.matter.Encloses x.matter ∧ q.matterSide.Encloses x.matterSide ∧
  q.clock.Encloses x.clock ∧ q.signal.Encloses x.signal

private def point (q : Cell ℚ) : Cell Ball :=
  ⟨.point q.matter, .point q.matterSide, .point q.clock, .point q.signal⟩

private theorem encl_point_cell (q : Cell ℚ) : encloses (point q) q :=
  ⟨encl_point _, encl_point _, encl_point _, encl_point _⟩

private def ballArea (q : Cell Ball) : Ball :=
  (q.clock.mul q.matterSide).sub (q.signal.mul q.matter)

private def ballSpring (l c r : Ball) : Ball :=
  (Ball.point 6).mul ((((Ball.point 2).mul c).sub l).sub r)

private theorem encl_area {q : Cell Ball} {x : Cell ℚ} (h : encloses q x) :
    (ballArea q).Encloses (area x) :=
  encl_sub (encl_mul h.2.2.1 h.2.1) (encl_mul h.2.2.2 h.1)

private theorem encl_spring {a b c : Ball} {x y z : ℚ}
    (hx : a.Encloses x) (hy : b.Encloses y) (hz : c.Encloses z) :
    (ballSpring a b c).Encloses (spring x y z) :=
  encl_mul (encl_point 6) (encl_sub (encl_sub (encl_mul (encl_point 2) hy) hx) hz)

private def intervalStep (h : ℚ) (old left now right : Cell Ball) : Cell Ball :=
  let p := now.matter
  let b := now.matterSide
  let c := now.clock
  let v := now.signal
  let g := ballSpring (ballArea left) (ballArea now) (ballArea right)
  let m := (p.pow 2).add (b.pow 2)
  let r := (c.pow 2).add (v.pow 2)
  let k := m.add (((Ball.point 3).mul (((r.sub (.point 361)).pow 5))).mul (.point ((19^8 : ℚ)⁻¹)))
  let σ := m.add r
  let time := Ball.point (h^2)
  let twice := Ball.point 2
  let bond := Ball.point ((361 : ℚ)⁻¹)
  ⟨((((twice.mul p).sub old.matter).sub (time.mul
      ((σ.mul p).sub (((twice.mul v).mul g).mul bond))))).round,
   ((((twice.mul b).sub old.matterSide).sub (time.mul
      ((σ.mul b).add (((twice.mul c).mul g).mul bond))))).round,
   ((((twice.mul c).sub old.clock).sub (time.mul
      (((k.mul c).add (twice.mul (ballSpring left.clock c right.clock))).add
        (((twice.mul b).mul g).mul bond))))).round,
   ((((twice.mul v).sub old.signal).sub (time.mul
      (((k.mul v).add (twice.mul (ballSpring left.signal v right.signal))).sub
        (((twice.mul p).mul g).mul bond))))).round⟩

set_option maxHeartbeats 1600000 in
private theorem encl_step (h : ℚ) {a b c d : Cell Ball} {w x y z : Cell ℚ}
    (ha : encloses a w) (hb : encloses b x) (hc : encloses c y) (hd : encloses d z) :
    encloses (intervalStep h a b c d) (advanceCell h w x y z) := by
  obtain ⟨ho₀, ho₁, ho₂, ho₃⟩ := ha
  have hg := encl_spring (encl_area hb) (encl_area hc) (encl_area hd)
  obtain ⟨hp, hq, hr, hv⟩ := hc
  have hm := encl_add (encl_pow hp 2) (encl_pow hq 2)
  have hrad := encl_add (encl_pow hr 2) (encl_pow hv 2)
  have hk := encl_add hm (encl_mul (encl_mul (encl_point 3)
    (encl_pow (encl_sub hrad (encl_point 361)) 5)) (encl_point ((19^8 : ℚ)⁻¹)))
  have hsum := encl_add hm hrad
  have hclock := encl_spring hb.2.2.1 hr hd.2.2.1
  have hsignal := encl_spring hb.2.2.2 hv hd.2.2.2
  have step {a b c : Ball} {x y z : ℚ}
      (hx : a.Encloses x) (hy : b.Encloses y) (hz : c.Encloses z) :=
    encl_round (encl_sub (encl_sub (encl_mul (encl_point 2) hx) hy)
      (encl_mul (encl_point (h^2)) hz))
  have areaTerm {a : Ball} {x : ℚ} (hx : a.Encloses x) :=
    encl_mul (encl_mul (encl_mul (encl_point 2) hx) hg) (encl_point ((361 : ℚ)⁻¹))
  simp only [encloses, intervalStep, advanceCell, advanceLoaded, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact step hp ho₀ (encl_sub (encl_mul hsum hp) (areaTerm hv))
  · exact step hq ho₁ (encl_add (encl_mul hsum hq) (areaTerm hr))
  · exact step hr ho₂ (encl_add (encl_add (encl_mul hk hr)
      (encl_mul (encl_point 2) hclock)) (areaTerm hq))
  · exact step hv ho₃ (encl_sub (encl_add (encl_mul hk hv)
      (encl_mul (encl_point 2) hsignal)) (areaTerm hp))


/-- Resample the same initial values and forward rates at a chosen step.
At 1/16 with the light present this is the original solid control. -/
def preparedSolid (h : ℚ) (lit now : Bool) (z : ℤ) : Cell ℚ :=
  ⟨if z = 1 then (if now then 22 else 22-176*h) else 0, 0,
    if z = 1 then 15 else 19,
    if lit && decide (z = 0) then (if now then 1 else 1-16*h) else 0⟩

theorem original_solid_data (t : Bool) (z : ℤ) :
    preparedSolid (1/16) true t z = launchLayer true t z := by
  by_cases h₁ : z = 1 <;> by_cases h₀ : z = 0 <;> cases t <;>
    norm_num [preparedSolid, launchLayer, h₁, h₀]

def solidHistory (h : ℚ) (lit : Bool) : ℕ → ℤ → Cell ℚ :=
  exactHistory h (preparedSolid h lit false) (preparedSolid h lit true)

private abbrev Board := Vector (Cell Ball) 33

private def coordinate (i : Fin 33) : ℤ := (i.val : ℤ)-16
private def leftOf (i : Fin 33) : Fin 33 := ⟨i.val-1, by omega⟩
private def rightOf (i : Fin 33) : Fin 33 := ⟨min (i.val+1) 32, by omega⟩

private def boards (h : ℚ) (lit : Bool) : ℕ → Board × Board
  | 0 => (.ofFn fun i => point (preparedSolid h lit false (coordinate i)),
          .ofFn fun i => point (preparedSolid h lit true (coordinate i)))
  | n+1 =>
    let (old, now) := boards h lit n
    (now, .ofFn fun i => intervalStep h (old.get i) (now.get (leftOf i)) (now.get i)
      (now.get (rightOf i)))

private theorem board_get (f : Fin 33 → Cell Ball) (i : Fin 33) :
    (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

set_option maxHeartbeats 1600000 in
private theorem boards_sound (h : ℚ) (lit : Bool) (n : ℕ) :
    (∀ i : Fin 33, n ≤ i.val → i.val+n < 33 →
      encloses ((boards h lit n).1.get i) (solidHistory h lit n (coordinate i))) ∧
    (∀ i : Fin 33, n+1 ≤ i.val → i.val+(n+1) < 33 →
      encloses ((boards h lit n).2.get i) (solidHistory h lit (n+1) (coordinate i))) := by
  induction n with
  | zero =>
    constructor
    · intro i _ _
      simp only [boards, board_get]
      exact encl_point_cell (preparedSolid h lit false (coordinate i))
    · intro i _ _
      simp only [boards, board_get]
      exact encl_point_cell (preparedSolid h lit true (coordinate i))
  | succ n ih =>
    constructor
    · exact ih.2
    · intro i hlo hhi
      have left_eq : coordinate (leftOf i) = coordinate i-1 := by
        unfold coordinate leftOf
        dsimp
        omega
      have right_eq : coordinate (rightOf i) = coordinate i+1 := by
        unfold coordinate rightOf
        simp only
        have hm : min (i.val+1) 32 = i.val+1 := min_eq_left (by omega)
        rw [hm]
        omega
      change encloses
        ((Vector.ofFn fun j => intervalStep h ((boards h lit n).1.get j)
          ((boards h lit n).2.get (leftOf j)) ((boards h lit n).2.get j)
          ((boards h lit n).2.get (rightOf j))).get i)
        (advanceCell h (solidHistory h lit n (coordinate i))
          (solidHistory h lit (n+1) (coordinate i-1))
          (solidHistory h lit (n+1) (coordinate i))
          (solidHistory h lit (n+1) (coordinate i+1)))
      rw [board_get]
      refine encl_step _ ?_ ?_ ?_ ?_
      · exact ih.1 i (by omega) (by omega)
      · rw [← left_eq]
        exact ih.2 (leftOf i) (by simp [leftOf]; omega) (by simp [leftOf]; omega)
      · exact ih.2 i (by omega) (by omega)
      · rw [← right_eq]
        exact ih.2 (rightOf i) (by simp [rightOf]; omega) (by simp [rightOf]; omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
/-- The lit and unlit solid material both leave the bounded preparation at
the original step. The bound is certified with outward-rounded rationals. -/
theorem solid_wall_escape (lit : Bool) :
    (10^32 : ℚ) < (solidHistory (1/16) lit 12 1).clock := by
  have h := (boards_sound (1/16) lit 11).2 (17 : Fin 33) (by decide) (by decide)
  have hl : (10^32 : ℚ) <
      ((boards (1/16) lit 11).2.get 17).clock.mid -
        ((boards (1/16) lit 11).2.get 17).clock.rad := by
    cases lit <;> decide +kernel
  have he := (abs_le.mp h.2.2.1).1
  change -((boards (1/16) lit 11).2.get 17).clock.rad ≤
    (solidHistory (1/16) lit 12 1).clock - ((boards (1/16) lit 11).2.get 17).clock.mid at he
  linarith only [hl, he]

end YoungInterference.SlitWallCertificate
