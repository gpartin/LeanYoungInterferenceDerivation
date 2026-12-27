/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.SlitDirectional
import LeanYoungInterferenceDerivation.Window

/-! # Local-screen error terms for the exact live slit experiment -/

namespace YoungInterference.SlitScreenTransfer

noncomputable section
open LiveSlits SlitDirectional Stage1Native
open scoped BigOperators

/-- Real axial restoring force, including its sign as a potential gradient. -/
def restoring (r : ℝ) : ℝ := (3*(r^2-361)^5/19^8)*r

theorem restoring_is_native (r : ℝ) :
    restoring r = Native.well ![r,0,0]*r := by
  norm_num [restoring, Native.well, Native.radiusSq, Fin.sum_univ_succ]

/-- The native radial restoring term stiffens as the wall leaves its
prepared range. The slope measures the well contribution alone. -/
theorem restoring_slope (r : ℝ) : HasDerivAt restoring
    (3*(r^2-361)^4*(11*r^2-361)/19^8) r := by
  have h := ((((hasDerivAt_id r).pow 2).sub_const 361).pow 5).const_mul 3
  have hh := (h.div_const (19^8)).mul (hasDerivAt_id r)
  convert hh using 1
  · rfl
  · simp [Pi.pow_apply]
    ring

/-- At radial value 24 the local restoring slope alone exceeds the scalar
centered-step threshold for the original step. -/
theorem original_step_above_radial_threshold :
    4 < ((1:ℝ)/16)^2 * (3*((24:ℝ)^2-361)^4*(11*(24:ℝ)^2-361)/19^8) := by
  norm_num

/-- At one site, take a time tone from the unchanged history and subtract
the identical observation when both apertures are filled. A choice of
normalization changes the observation units only. -/
def screenRecord (g : Port → Bool) (x : Stage1Native.SharedAction.CubicSite) (times : Finset ℕ)
    (omega normalization : ℝ) : ℂ :=
  (normalization : ℂ) *
    ∑ n ∈ times, Window.phaseWeight omega (1/16) n * (excess g n x : ℂ)

/-- The two complex discrepancies needed at a local detector. These are
computed from the original two-open, left-only and right-only histories.
Their long-range decay is a separate propagation estimate. -/
def screenDefects (x : Stage1Native.SharedAction.CubicSite) (times : Finset ℕ)
    (omega normalization k : ℝ) : ℂ × ℂ :=
  let left := screenRecord (only .left) x times omega normalization
  let right := screenRecord (only .right) x times omega normalization
  let total := screenRecord both x times omega normalization
  (total-left-right, right-phasor (24*k)*left)

/-- An explicit error on the local-screen Young intensity in terms of the
actual measured additivity and propagation-phase defects. This becomes a
far-screen theorem only with an independent uniform decay estimate. -/
theorem local_screen_error (x : Stage1Native.SharedAction.CubicSite) (times : Finset ℕ)
    (omega normalization k : ℝ) :
    let left := screenRecord (only .left) x times omega normalization
    let total := screenRecord both x times omega normalization
    let d := screenDefects x times omega normalization k
    let error := ‖d.1‖+‖d.2‖
    |Complex.normSq total - 4*(Real.cos (12*k))^2*Complex.normSq left| ≤
      error*(2*‖(1+phasor (24*k))*left‖+error) := by
  dsimp only
  let left := screenRecord (only .left) x times omega normalization
  let total := screenRecord both x times omega normalization
  let d := screenDefects x times omega normalization k
  let error := ‖d.1‖+‖d.2‖
  let prediction := (1+phasor (24*k))*left
  have he : total-prediction = d.1+d.2 := by
    dsimp [total, prediction, left, d, screenDefects]
    ring
  have hd : ‖total-prediction‖ ≤ error := by
    rw [he]
    exact norm_add_le _ _
  have hi := LocalDetector.intensity_error total prediction error (by positivity) hd
  have hp : Complex.normSq prediction = 4*(Real.cos (12*k))^2*Complex.normSq left := by
    unfold prediction
    rw [Complex.normSq_mul, reinforcement_factor, show 24*k/2 = 12*k by ring]
  rw [hp] at hi
  exact hi

end
end YoungInterference.SlitScreenTransfer
