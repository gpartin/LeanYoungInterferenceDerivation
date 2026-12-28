/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.ExteriorScreen
import LeanYoungInterferenceDerivation.LayeredMargin
import LeanYoungInterferenceDerivation.DarkExteriorDecay

/-! # Frozen layered wall as a reference for the live raw screen -/
namespace YoungInterference.FrozenWallReference

open ExteriorScreen FixedScaleScreen SlitPlanar SlitSheet Filter
open scoped Topology

noncomputable section

def heldLayer (s : FixedScaleWall.Factor) (c : Point → ℝ) (u : Layer) : Point → Cell ℂ :=
  fun x => ⟨FixedScaleWall.matter s x, 0, c x, u x⟩

/-- Only the projected transverse component of the exact force is advanced.
Both initial transverse layers are inherited from the original launch. -/
def frozenSignal (s : FixedScaleWall.Factor) (c : Point → ℝ) : ℕ → Layer
  | 0 => signal s c 0
  | 1 => signal s c 1
  | n+2 => fun x => (LayeredWall.step LayeredWall.h
    (heldLayer s c (frozenSignal s c n)) (heldLayer s c (frozenSignal s c (n+1))) x).signal

def frozenLayer (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Point → Cell ℂ :=
  heldLayer s c (frozenSignal s c n)

theorem frozen_signal_step (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) (x : Point) :
    frozenSignal s c (n+2) x = 2*frozenSignal s c (n+1) x-frozenSignal s c n x+
      (LayeredWall.h : ℂ)^2*(-2*bondLoad (frozenSignal s c (n+1)) x+
        matterLoad (frozenLayer s c (n+1)) x+wellLoad (frozenLayer s c (n+1)) x+
        areaLoad (frozenLayer s c (n+1)) x) := by
  rw [frozenSignal]
  have hsignal (u : Layer) : Cell.signal ∘ heldLayer s c u = u := rfl
  simp only [frozenLayer, LayeredWall.step, heldLayer, matterLoad, wellLoad, areaLoad,
    LayeredWellProduct.density, LayeredWellProduct.well, hsignal, Complex.ofReal_add]
  ring

def frozenSources (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) : Source :=
  fun n => boundary mask (frozenSignal s c (n+1))+
    restricted mask (matterLoad (frozenLayer s c (n+1)))+
    restricted mask (wellLoad (frozenLayer s c (n+1)))+
    restricted mask (areaLoad (frozenLayer s c (n+1)))

def frozenExterior (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Phase :=
  (restricted mask (frozenSignal s c n), restricted mask (frozenSignal s c (n+1)))

theorem frozen_exterior_step (mask : Layer) (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) :
    frozenExterior mask s c (n+1) =
      shift mask (frozenExterior mask s c n)+kick (frozenSources mask s c n) := by
  apply Prod.ext
  · simp [frozenExterior, kick]
  · funext x
    simp only [frozenExterior, shift_apply, kick, frozenSources, Prod.snd_add, freeLayer,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      boundary, ExteriorScreen.spring, restricted]
    rw [frozen_signal_step]
    ring

theorem matter_zero_at_cut (s : FixedScaleWall.Factor) (x : Point)
    (hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2) :
    FixedScaleWall.matter s x = 0 := by
  have hs : 0 < (s : ℤ) := by exact_mod_cast s.pos
  have hr : 0 ≤ 2*((s : ℤ)/8) := by omega
  have hm := DarkExteriorDecay.exterior_material_free s x (FixedScaleWall.wrap s x) hx
    (by simp [DarkExteriorDecay.box, hr])
  simpa only [FixedScaleWall.matter_periodic] using hm

/-- In the frozen reference the cut-71 exterior has zero local matter.
Its reciprocal area force vanishes there even at the crossing bonds. -/
theorem frozen_sources_exterior (s : FixedScaleWall.Factor) (c : Point → ℝ) :
    frozenSources (depthMask s 71) s c = fun n =>
      boundary (depthMask s 71) (frozenSignal s c (n+1))+
        restricted (depthMask s 71) (wellLoad (frozenLayer s c (n+1))) := by
  funext n x
  by_cases hx : 71*(s : ℤ) ≤ (FixedScaleWall.wrap s x).2
  · have hm := matter_zero_at_cut s x hx
    simp [frozenSources, restricted, depthMask, hx, matterLoad, areaLoad, frozenLayer,
      heldLayer, hm, LayeredWellProduct.density]
  · simp [frozenSources, restricted, depthMask, hx]

theorem frozen_exterior_response (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) :
    restricted (depthMask s 71) (frozenSignal s c (n+1)) =
      response (depthMask s 71) (frozenSources (depthMask s 71) s c) n := by
  have hzero : frozenExterior (depthMask s 71) s c 0 = 0 :=
    exterior_starts_empty s c 71 (by norm_num)
  exact congrArg Prod.snd
    (causalSum_of_step (shift (depthMask s 71)) (frozenExterior (depthMask s 71) s c)
      (fun j => kick (frozenSources (depthMask s 71) s c j)) hzero
      (frozen_exterior_step (depthMask s 71) s c) n)

def frozenScreen (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℂ :=
  referenceRecord (detectorEvents s y) (detectorWeight s y)
    (fun e => frozenSignal s c (e.1+1) e.2)

theorem frozen_screen_of_sources (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    frozenScreen s c y = driveRecord s y (depthMask s 71) (frozenSources (depthMask s 71) s c) := by
  unfold frozenScreen driveRecord referenceRecord
  apply Finset.sum_congr rfl
  intro e he
  have h := congrFun (frozen_exterior_response s c e.1) e.2
  rw [restricted, detector_in_exterior s y 71 (by norm_num) e he, one_mul] at h
  exact congrArg (fun z => detectorWeight s y e*z) h

def receivedDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) : ℂ :=
  driveRecord s y (depthMask s 71) (sources (depthMask s 71) s c-frozenSources (depthMask s 71) s c)

/-- The difference of source histories is propagated only as a reference
defect. The detector on the left is the exact unsubtracted live screen. -/
theorem raw_screen_eq_frozen_add_defect (s : FixedScaleWall.Factor) (c : Point → ℝ) (y : ℤ) :
    rawScreen s c y = frozenScreen s c y+receivedDefect s c y := by
  rw [raw_screen_of_cut s c y 71 (by norm_num) (by norm_num), frozen_screen_of_sources,
    receivedDefect, ← driveRecord_add]
  congr 1
  abel

theorem live_margin_of_frozen_budget (s : FixedScaleWall.Factor) (c : Point → ℝ)
    (bright dark : ℤ) (k L R : ℝ) (hk : 0 ≤ k)
    (hlin : -L ≤ LayeredMargins.linearMargin k (frozenScreen s c bright) (frozenScreen s c dark)
      (receivedDefect s c bright) (receivedDefect s c dark))
    (hdark : Complex.normSq (receivedDefect s c dark) ≤ R)
    (href : L+R < LayeredMargins.margin k (frozenScreen s c bright) (frozenScreen s c dark)) :
    0 < LayeredMargins.margin k (rawScreen s c bright) (rawScreen s c dark) := by
  rw [raw_screen_eq_frozen_add_defect s c bright, raw_screen_eq_frozen_add_defect s c dark,
    LayeredMargins.margin_error_exact]
  linarith only [hlin, hdark, href, mul_nonneg hk (Complex.normSq_nonneg (receivedDefect s c bright))]

theorem live_power_limit_of_frozen (s : ℕ → FixedScaleWall.Factor) (c : ℕ → Point → ℝ)
    (y : ℤ) (a : ℂ)
    (hf : Tendsto (fun n => frozenScreen (s n) (c n) y) atTop (𝓝 a))
    (hd : Tendsto (fun n => receivedDefect (s n) (c n) y) atTop (𝓝 0)) :
    Tendsto (fun n => Complex.normSq (rawScreen (s n) (c n) y)) atTop (𝓝 (Complex.normSq a)) := by
  have ht : Tendsto (fun n => rawScreen (s n) (c n) y) atTop (𝓝 a) := by
    simpa only [← raw_screen_eq_frozen_add_defect, add_zero] using hf.add hd
  exact (Complex.continuous_normSq.tendsto a).comp ht

end
end YoungInterference.FrozenWallReference
