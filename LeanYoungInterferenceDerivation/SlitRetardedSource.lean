/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitSheet

/-! # Retarded decomposition of the exact matched live-slit record -/

namespace YoungInterference.SlitRetardedSource

open SlitPlanar SlitSheet SlitDirectional LiveSlits Stage1Native.SharedAction

noncomputable section

def transverseLoad (q : Point → Cell ℝ) (x : Point) : ℝ :=
  let a := q x
  let matterDensity := a.matter^2+a.matterSide^2
  let radiusSq := a.clock^2+a.signal^2
  (matterDensity+3*(radiusSq-361)^5/19^8)*a.signal -
    2*a.matter*bondLoad (area ∘ q) x/361

def signal (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  (history g n x : Cell ℝ).signal

def excessSignal (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  signal g n x - signal sealed n x

theorem native_transverse_step (g : Port → Bool) (n : ℕ) (x : Point) :
    signal g (n+2) x = 2*signal g (n+1) x - signal g n x -
      (1/16)^2*(2*bondLoad (signal g (n+1)) x + transverseLoad (history g (n+1)) x) := by
  unfold signal
  simp only [history, nextSheet, advanceLoaded, transverseLoad, Function.comp_def]
  ring

private theorem load_sub (a b : Point → ℝ) (x : Point) :
    bondLoad (fun p => a p-b p) x = bondLoad a x-bondLoad b x := by
  unfold bondLoad
  ring

/-- The matched screen signal obeys the vacuum spring equation with the
difference of the two exact nonlinear transverse loads as a drive. Both
loads come from the live histories. -/
theorem forced_excess_step (g : Port → Bool) (n : ℕ) (x : Point) :
    excessSignal g (n+2) x = 2*excessSignal g (n+1) x - excessSignal g n x -
      (1/16)^2*(2*bondLoad (excessSignal g (n+1)) x +
        (transverseLoad (history g (n+1)) x-transverseLoad (history sealed (n+1)) x)) := by
  have h := native_transverse_step g n x
  have hs := native_transverse_step sealed n x
  unfold excessSignal
  rw [h, hs, load_sub]
  ring

def drive (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  transverseLoad (history g (n+1)) x - transverseLoad (history sealed (n+1)) x

private def freeTick (p q : Point → ℝ) (x : Point) : ℝ :=
  2*q x-p x-(1/16)^2*(2*bondLoad q x)

/-- The exact zero-data response of the native transverse spring operator
to a supplied load. The operator and the time step come from the action. -/
def retarded (source : ℕ → Point → ℝ) : ℕ → Point → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => fun x => freeTick (retarded source n) (retarded source (n+1)) x -
      (1/16)^2*source n x

private theorem excess_seed (g : Port → Bool) (x : Point) :
    excessSignal g 0 x = 0 ∧ excessSignal g 1 x = 0 := by
  constructor <;> simp [excessSignal, signal, history, seed, launchLayer]

theorem exact_reconstruction (g : Port → Bool) (n : ℕ) (x : Point) :
    retarded (drive g) n x = excessSignal g n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (excess_seed g x).1.symm
  | one => exact (excess_seed g x).2.symm
  | more n h₀ h₁ =>
    rw [retarded, forced_excess_step]
    unfold freeTick
    rw [funext h₀, funext h₁]
    unfold drive
    ring

theorem retarded_zero (n : ℕ) (x : Point) : retarded 0 n x = 0 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    simp only [retarded, funext h₀, funext h₁]
    norm_num [freeTick, bondLoad]

private theorem load_add (a b : Point → ℝ) (x : Point) :
    bondLoad (fun p => a p+b p) x = bondLoad a x+bondLoad b x := by
  unfold bondLoad
  ring

theorem add_sources (f g : ℕ → Point → ℝ) (n : ℕ) (x : Point) :
    retarded (fun j y => f j y+g j y) n x = retarded f n x + retarded g n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [retarded]
  | one => simp [retarded]
  | more n h₀ h₁ =>
    simp only [retarded, funext h₀, funext h₁, freeTick, load_add]
    ring

def early (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  if n ≤ 4 then drive g n x else 0

def late (g : Port → Bool) (n : ℕ) (x : Point) : ℝ :=
  if n ≤ 4 then 0 else drive g n x

/-- An exact description of subtracting only the propagated late load.
The two components sum to the original live measurement at every site
and layer, including inside the nominal long-wave arrival window. -/
theorem split_arrival (g : Port → Bool) (n : ℕ) (x : Point) :
    excessSignal g n x = retarded (early g) n x + retarded (late g) n x := by
  have he : (fun j y => early g j y+late g j y) = drive g := by
    funext j y
    by_cases h : j ≤ 4 <;> simp [early, late, h]
  rw [← add_sources, he, exact_reconstruction]

private theorem read_on_sheet (g : Port → Bool) (n : ℕ) (x : Point) :
    excessSignal g n x = excess g n (![x.1,0,x.2] : CubicSite) := by
  unfold excessSignal signal excess
  rw [reading_is_sheet, reading_is_sheet]
  rfl

private theorem excess_split (n : ℕ) (hn : n ≤ 6) (x : Point) :
    excessSignal both n x = excessSignal (only .left) n x + excessSignal (only .right) n x := by
  simp only [read_on_sheet]
  exact causal_aperture_split n hn _

private theorem shift_source_coordinate (x : Point) (a b : ℤ) :
    move (move x (-24) 0) a b = move (move x a b) (-24) 0 := by
  apply Prod.ext <;> dsimp [move] <;> ring

private theorem load_shift (f : Point → ℝ) (x : Point) :
    bondLoad (fun y => f (move y (-24) 0)) x = bondLoad f (move x (-24) 0) := by
  simp only [bondLoad, shift_source_coordinate]

private theorem excess_shift (n : ℕ) (x : Point) :
    excessSignal (only .right) n x = excessSignal (only .left) n (move x (-24) 0) := by
  simp only [read_on_sheet, translate_single]
  congr 2
  funext j
  fin_cases j <;> simp [offset, move]
  ring

private theorem drive_from_field (g : Port → Bool) (n : ℕ) (x : Point) :
    drive g n x =
      256 * (2*excessSignal g (n+1) x - excessSignal g n x - excessSignal g (n+2) x) -
        2*bondLoad (excessSignal g (n+1)) x := by
  have he := forced_excess_step g n x
  unfold drive
  rw [he]
  ring

theorem early_drive_splits :
    early both = fun n x => early (only .left) n x + early (only .right) n x := by
  funext n x
  unfold early
  by_cases hn : n ≤ 4
  · have he (j : ℕ) (hj : j ≤ 6) : excessSignal both j =
        fun p => excessSignal (only .left) j p + excessSignal (only .right) j p :=
      funext (excess_split j hj)
    simp only [hn, ite_true, drive_from_field, he n (by omega),
      he (n+1) (by omega), he (n+2) (by omega), load_add]
    ring
  · simp [hn]

theorem early_drive_translates :
    early (only .right) = fun n x => early (only .left) n (move x (-24) 0) := by
  funext n x
  unfold early
  by_cases hn : n ≤ 4
  · have he (j : ℕ) : excessSignal (only .right) j =
        fun p => excessSignal (only .left) j (move p (-24) 0) := funext (excess_shift j)
    simp only [hn, ite_true, drive_from_field, he, load_shift]
  · simp [hn]

theorem translated_response (f : ℕ → Point → ℝ) (n : ℕ) (x : Point) :
    retarded (fun j y => f j (move y (-24) 0)) n x =
      retarded f n (move x (-24) 0) := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    simp only [retarded, freeTick, funext h₀, funext h₁, load_shift]

/-- Retarded propagation preserves the exact two-translate structure of
the early live-source contribution at every range and layer. The late
contribution in split_arrival is required to recover the measured field. -/
theorem early_arrival_two_translates (n : ℕ) (x : Point) :
    retarded (early both) n x =
      retarded (early (only .left)) n x + retarded (early (only .left)) n (move x (-24) 0) := by
  conv_lhs => rw [early_drive_splits, add_sources]
  rw [early_drive_translates, translated_response]

theorem early_readout_agrees (g : Port → Bool) (n : ℕ) (x : Point) (hn : n ≤ 6) :
    retarded (early g) n x = excessSignal g n x := by
  have hz : retarded (late g) n x = 0 := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => rfl
    | one => rfl
    | more n h₀ h₁ =>
      have hh : n ≤ 4 := by omega
      have hq := funext fun p => h₁ p (by omega)
      have hp := funext fun p => h₀ p (by omega)
      simp [retarded, hq, hp, late, hh, freeTick, bondLoad]
  rw [split_arrival g n x, hz, add_zero]

private theorem load_quiet {f : Point → ℝ} {x : Point}
    (h : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → f (move x a b) = 0) :
    bondLoad f x = 0 := by
  have hc : f x = 0 := by simpa [move] using h 0 0 (by decide) (by decide)
  simp only [bondLoad, hc, h (-1) 0 (by decide) (by decide),
    h 1 0 (by decide) (by decide), h 0 (-1) (by decide) (by decide),
    h 0 1 (by decide) (by decide), h (-1) (-1) (by decide) (by decide),
    h (-1) 1 (by decide) (by decide), h 1 (-1) (by decide) (by decide),
    h 1 1 (by decide) (by decide)]
  ring

private theorem neighbor_distance (x : Point) (a b : ℤ) (ha : |a| ≤ 1) :
    |x.1+12| ≤ |(move x a b).1+12|+1 := by
  have h := abs_add_le ((move x a b).1+12) (-a)
  rw [show (move x a b).1+12+(-a) = x.1+12 by simp [move]; ring, abs_neg] at h
  omega

private theorem left_excess_support (n : ℕ) (x : Point)
    (he : (5:ℤ)+(n:ℤ) < |x.1+12|) : excessSignal (only .left) n x = 0 := by
  rw [read_on_sheet]
  apply single_support
  change (5:ℤ)+(n:ℤ) < |x.1-(-12)|
  simpa using he

private theorem early_left_support (n : ℕ) (x : Point) (hx : (11:ℤ) < |x.1+12|) :
    early (only .left) n x = 0 := by
  by_cases hn : n ≤ 4
  · have hquiet : bondLoad (excessSignal (only .left) (n+1)) x = 0 := by
      apply load_quiet
      intro a b ha _
      have hb := neighbor_distance x a b ha
      exact left_excess_support (n+1) _ (by omega)
    simp only [early, hn, ite_true, drive_from_field, hquiet,
      left_excess_support n x (by omega), left_excess_support (n+1) x (by omega),
      left_excess_support (n+2) x (by omega)]
    ring
  · simp [early, hn]

theorem early_arrival_support (n : ℕ) (x : Point)
    (hx : (11:ℤ)+(n:ℤ) < |x.1+12|) :
    retarded (early (only .left)) n x = 0 := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    have hquiet : bondLoad (retarded (early (only .left)) (n+1)) x = 0 := by
      apply load_quiet
      intro a b ha _
      have hb := neighbor_distance x a b ha
      exact h₁ _ (by omega)
    simp [retarded, freeTick, h₀ x (by omega), h₁ x (by omega), hquiet,
      early_left_support n x (by omega)]

/-- Spatial Fourier receiver for a retarded contribution along one
downstream row. At each layer the early aperture response has finite
support, even at arbitrarily large observation depth. -/
def angularArrival (g : Port → Bool) (n : ℕ) (z : ℤ) (k : ℝ) : ℂ :=
  ∑' i : ℤ, phasor (k*(i:ℝ)) * (retarded (early g) n (i,z) : ℂ)

private theorem angular_summable (n : ℕ) (z d : ℤ) (k : ℝ) :
    Summable (fun i : ℤ => phasor (k*(i:ℝ)) *
      (retarded (early (only .left)) n (i-d,z) : ℂ)) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (d-23-(n:ℤ)) (d-1+(n:ℤ)))
  intro i hi
  have ho : (11:ℤ)+(n:ℤ) < |(i-d)+12| := by
    by_contra! h
    have h' := abs_le.mp h
    exact hi (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [early_arrival_support n (i-d,z) ho, Complex.ofReal_zero, mul_zero]

private theorem angular_reindex (n : ℕ) (z : ℤ) (k : ℝ) :
    (∑' i : ℤ, phasor (k*(i:ℝ)) *
      (retarded (early (only .left)) n (i-24,z) : ℂ)) =
      phasor (24*k) * angularArrival (only .left) n z k := by
  let f : ℤ → ℂ := fun i => phasor (k*(i:ℝ)) *
    (retarded (early (only .left)) n (i-24,z) : ℂ)
  change (∑' i, f i) = _
  rw [← (Equiv.addRight (24:ℤ)).tsum_eq f]
  have he (i : ℤ) : f (i+24) =
      phasor (24*k) * (phasor (k*(i:ℝ)) * (retarded (early (only .left)) n (i,z) : ℂ)) := by
    dsimp [f]
    rw [add_sub_cancel_right,
      show k*((i+24:ℤ):ℝ) = 24*k+k*(i:ℝ) by push_cast; ring, phasor_add]
    ring
  simp only [Equiv.coe_addRight, he, tsum_mul_left, angularArrival]

/-- At every downstream row and layer the reconstructed early
contribution has Young's angular factor. The theorem concerns the early
part of split_arrival, whose complementary late part is measured too. -/
theorem early_angular_young (n : ℕ) (z : ℤ) (k : ℝ) :
    Complex.normSq (angularArrival both n z k) =
      4*(Real.cos (12*k))^2*Complex.normSq (angularArrival (only .left) n z k) := by
  have h₀ : Summable (fun i : ℤ => phasor (k*(i:ℝ)) *
      (retarded (early (only .left)) n (i,z) : ℂ)) := by
    simpa using angular_summable n z 0 k
  have he : angularArrival both n z k =
      (1+phasor (24*k))*angularArrival (only .left) n z k := by
    conv_lhs => simp only [angularArrival, early_arrival_two_translates, move,
      Prod.fst, Prod.snd, add_zero, Complex.ofReal_add, mul_add]
    simp only [← sub_eq_add_neg, h₀.tsum_add (angular_summable n z 24 k), angular_reindex]
    change angularArrival (only .left) n z k + phasor (24*k)*angularArrival (only .left) n z k = _
    ring
  rw [he, Complex.normSq_mul, reinforcement_factor, show 24*k/2 = 12*k by ring]

end
end YoungInterference.SlitRetardedSource
