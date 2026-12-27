/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.LayeredWall
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # An exact periodic dark preparation for the layered wall -/
namespace YoungInterference.LayeredWall

open SlitSheet Set

noncomputable section

private abbrev Radius := Set.Icc (7 : ℝ) 19
local instance : Fact ((7 : ℝ) ≤ 19) := ⟨by norm_num⟩

private def response (p x : ℝ) : ℝ :=
  (40 + p^2 + 3*(x^2-361)^5/19^8)*x

private theorem response_strict (p : ℝ) : StrictMonoOn (response p) (Set.Icc 7 19) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 7 19) (by unfold response; fun_prop)
  intro x hx
  have hx₀ : 7 ≤ x := (interior_subset hx).1
  have hx₂ : 49 ≤ x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₀) (show 0 ≤ x+7 by linarith)]
  have ht : HasDerivAt (fun y : ℝ => y^2 - 361) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).sub_const 361 using 1 <;> simp
  have hw := (((ht.pow 5).const_mul 3).div_const (19^8)).const_add (40 + p^2)
  have hd : HasDerivAt (response p)
      (40 + p^2 + 3*(x^2-361)^4*(11*x^2-361)/19^8) x := by
    convert hw.mul (hasDerivAt_id x) using 1
    · funext y
      simp [response, Pi.mul_apply, Pi.pow_apply]
    · simp [Pi.pow_apply]
      ring
  rw [hd.deriv]
  have hn : 0 ≤ 11*x^2-361 := by linarith
  positivity

private theorem response_range (p b : ℝ) (hp : p ∈ Set.Icc 0 22)
    (hb : b ∈ Set.Icc 280 760) : ∃ x : Radius, response p x = b := by
  have hp₂ : p^2 ≤ 22^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 22+p by linarith [hp.1])]
  have hlow : response p 7 ≤ 280 := by
    norm_num [response]
    linarith
  have hhigh : 760 ≤ response p 19 := by norm_num [response]; nlinarith [sq_nonneg p]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (7:ℝ) ≤ 19 by norm_num)
    (f := response p) (by unfold response; fun_prop) ⟨hlow.trans hb.1, hb.2.trans hhigh⟩
  exact ⟨⟨x,hx⟩, he⟩

private def respond (p b : ℝ) (hp : p ∈ Set.Icc 0 22) (hb : b ∈ Set.Icc 280 760) : Radius :=
  (response_range p b hp hb).choose

private theorem respond_correct (p b : ℝ) (hp : p ∈ Set.Icc 0 22) (hb : b ∈ Set.Icc 280 760) :
    response p (respond p b hp hb) = b :=
  (response_range p b hp hb).choose_spec

private def wrap (x : Point) : Point := (x.1 % 224, depth x)

private theorem wrap_move (x : Point) (a b : ℤ) :
    wrap (move (wrap x) a b) = wrap (move x a b) := by
  simp [wrap, move, depth, Int.emod_add_emod]

private theorem matter_wrap (l r : Bool) (x : Point) : matterAt l r (wrap x) = matterAt l r x := by
  have h₁ : baseline (wrap x) = baseline x := by
    simp [baseline, wrap, Int.emod_add_emod]
  have h₂ : depth (wrap x) = depth x := by simp [wrap, depth]
  unfold matterAt
  split_ifs <;> simp_all

private theorem matter_range (l r : Bool) (x : Point) : matterAt l r x ∈ Set.Icc 0 22 := by
  unfold matterAt
  split <;> norm_num

private def demand (f : Point → ℝ) (x : Point) : ℝ :=
  8*(f (move x (-1) 0)+f (move x 1 0)+f (move x 0 (-1))+f (move x 0 1)) +
    2*(f (move x (-1) (-1))+f (move x (-1) 1)+f (move x 1 (-1))+f (move x 1 1))

private theorem demand_mono (f g : Point → ℝ) (hfg : ∀ x, f x ≤ g x) (x : Point) :
    demand f x ≤ demand g x := by
  unfold demand
  linarith only [hfg (move x (-1) 0), hfg (move x 1 0), hfg (move x 0 (-1)),
    hfg (move x 0 1), hfg (move x (-1) (-1)), hfg (move x (-1) 1),
    hfg (move x 1 (-1)), hfg (move x 1 1)]

private theorem demand_range (f : Point → Radius) (x : Point) :
    demand (fun y => (f (wrap y) : ℝ)) x ∈ Set.Icc 280 760 := by
  have hl := demand_mono (fun _ => 7) (fun y => (f (wrap y) : ℝ)) (fun y => (f (wrap y)).2.1) x
  have hu := demand_mono (fun y => (f (wrap y) : ℝ)) (fun _ => 19) (fun y => (f (wrap y)).2.2) x
  norm_num [demand] at hl hu ⊢
  exact ⟨hl,hu⟩

private def layerMap (l r : Bool) : (Point → Radius) →o (Point → Radius) where
  toFun f x :=
    respond (matterAt l r x) (demand (fun y => (f (wrap y) : ℝ)) x)
      (matter_range l r x) (demand_range f x)
  monotone' := by
    intro f g hfg x
    have hm := demand_mono (fun y => (f (wrap y) : ℝ)) (fun y => (g (wrap y) : ℝ))
      (fun y => hfg (wrap y)) x
    change (respond _ _ _ _ : ℝ) ≤ (respond _ _ _ _ : ℝ)
    by_contra! hbad
    have hmono := response_strict (matterAt l r x) (respond _ _ _ _).2
      (respond _ _ _ _).2 hbad
    rw [respond_correct, respond_correct] at hmono
    exact (not_lt_of_ge hm) hmono

/-- The periodic radius is selected by the full scalar axial balance. -/
def equilibrium (l r : Bool) (x : Point) : ℝ := (OrderHom.lfp (layerMap l r) (wrap x) : Radius)

theorem equilibrium_range (l r : Bool) (x : Point) : equilibrium l r x ∈ Set.Icc 7 19 :=
  (OrderHom.lfp (layerMap l r) (wrap x)).2

theorem equilibrium_balanced (l r : Bool) : Balanced l r (equilibrium l r) := by
  intro x
  let q := OrderHom.lfp (layerMap l r)
  have hm := congrArg (fun f : Point → Radius => (f (wrap x) : ℝ))
    (OrderHom.map_lfp (layerMap l r))
  change (respond (matterAt l r (wrap x)) (demand (equilibrium l r) (wrap x))
    (matter_range l r (wrap x)) (demand_range q (wrap x)) : ℝ) =
    equilibrium l r x at hm
  have hv := respond_correct (matterAt l r (wrap x)) (demand (equilibrium l r) (wrap x))
    (matter_range l r (wrap x)) (demand_range q (wrap x))
  rw [hm, matter_wrap] at hv
  have hload : demand (equilibrium l r) (wrap x) = demand (equilibrium l r) x := by
    simp only [demand, equilibrium, wrap_move]
  rw [hload] at hv
  unfold response demand at hv
  unfold bondLoad
  linear_combination hv

theorem equilibrium_dark (l r : Bool) (t : ℕ) :
    step h (darkLayer l r (equilibrium l r) t) (darkLayer l r (equilibrium l r) (t+1)) =
      darkLayer l r (equilibrium l r) (t+2) := by
  apply dark_step l r _ (equilibrium_balanced l r)
  intro x
  have p := matter_range l r x
  have c := equilibrium_range l r x
  have hp₂ : matterAt l r x ^ 2 ≤ 22^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p.2) (show 0 ≤ 22+matterAt l r x by linarith [p.1])]
  have hc₂ : equilibrium l r x ^ 2 ≤ 19^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr c.2) (show 0 ≤ 19+equilibrium l r x by linarith [c.1])]
  have hz : 0 ≤ rotationReal (matterAt l r x) (equilibrium l r x) := by
    unfold rotationReal h
    norm_num
    linarith
  have ho : rotationReal (matterAt l r x) (equilibrium l r x) ≤ 1 := by
    unfold rotationReal
    have he : 0 ≤ h^2 * (matterAt l r x ^ 2 + equilibrium l r x ^ 2) := by positivity
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ 1 + rotationReal (matterAt l r x)
    (equilibrium l r x) by linarith)]

end
end YoungInterference.LayeredWall
