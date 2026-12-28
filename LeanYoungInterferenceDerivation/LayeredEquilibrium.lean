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

open SlitSheet SlitPlanar Set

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

/-- The exact axial balance works on any periodic refinement of the
material pattern. The local response and all bond weights are reused. -/
theorem exists_periodic_axial_balance (wrap : Point → Point)
    (hwrap : ∀ x a b, wrap (move (wrap x) a b) = wrap (move x a b))
    (hidem : ∀ x, wrap (wrap x) = wrap x)
    (p : Point → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 22)
    (hperiodic : ∀ x, p (wrap x) = p x) :
    ∃ c : Point → ℝ, (∀ x, c x ∈ Set.Icc 7 19) ∧ (∀ x, c (wrap x) = c x) ∧
      ∀ x, (p x^2 + 3*((c x)^2-361)^5/19^8)*c x + 2*bondLoad c x = 0 := by
  have hdem (f : Point → Radius) (x : Point) :
      demand (fun y => (f (wrap y) : ℝ)) x ∈ Set.Icc 280 760 := by
    have hl := demand_mono (fun _ => 7) (fun y => (f (wrap y) : ℝ)) (fun y => (f (wrap y)).2.1) x
    have hu := demand_mono (fun y => (f (wrap y) : ℝ)) (fun _ => 19) (fun y => (f (wrap y)).2.2) x
    norm_num [demand] at hl hu ⊢
    exact ⟨hl, hu⟩
  let mp : (Point → Radius) →o (Point → Radius) :=
    ⟨fun f x => respond (p x) (demand (fun y => (f (wrap y) : ℝ)) x) (hp x) (hdem f x),
      by
        intro f g hfg x
        have hm := demand_mono (fun y => (f (wrap y) : ℝ)) (fun y => (g (wrap y) : ℝ))
          (fun y => hfg (wrap y)) x
        change (respond _ _ _ _ : ℝ) ≤ (respond _ _ _ _ : ℝ)
        by_contra! hb
        have he := response_strict (p x) (respond _ _ _ _).2 (respond _ _ _ _).2 hb
        rw [respond_correct, respond_correct] at he
        exact (not_lt_of_ge hm) he⟩
  let q := OrderHom.lfp mp
  let c : Point → ℝ := fun x => q (wrap x)
  refine ⟨c, fun x => (q (wrap x)).2, fun x => by simp [c, hidem], ?_⟩
  intro x
  have hm := congrArg (fun f : Point → Radius => (f (wrap x) : ℝ)) (OrderHom.map_lfp mp)
  change (respond (p (wrap x)) (demand c (wrap x)) (hp (wrap x)) (hdem q (wrap x)) : ℝ)
    = c x at hm
  have he := respond_correct (p (wrap x)) (demand c (wrap x)) (hp (wrap x)) (hdem q (wrap x))
  rw [hm, hperiodic] at he
  have hf : demand c (wrap x) = demand c x := by simp only [demand, c, hwrap]
  rw [hf] at he
  unfold response demand at he
  unfold bondLoad
  linear_combination he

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

/-- Signed axial force residual in the scalar dark preparation. -/
def axialResidual (l r : Bool) (f : Point → ℝ) (x : Point) : ℝ :=
  (matterAt l r x ^ 2 + 3*((f x)^2-361)^5/19^8)*(f x) + 2*bondLoad f x

private def onsiteForce (p x : ℝ) : ℝ := (p^2 + 3*(x^2-361)^5/19^8)*x

private theorem onsite_strict (p : ℝ) : StrictMonoOn (onsiteForce p) (Set.Icc 7 19) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 7 19) (by unfold onsiteForce; fun_prop)
  intro x hx
  have hx' : x ∈ Set.Ioo (7 : ℝ) 19 := by simpa [interior_Icc] using hx
  have h49 : 49 ≤ x^2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hx'.1.le) (show 0 ≤ x+7 by linarith [hx'.1])
    nlinarith
  have h361 : x^2 < 361 := by
    have hprod := mul_pos (sub_pos.mpr hx'.2) (show 0 < 19+x by linarith [hx'.1])
    nlinarith
  have hs : HasDerivAt (fun y : ℝ => y^2 - 361) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).sub_const 361 using 1 <;> simp
  have hw := (((hs.pow 5).const_mul 3).div_const (19^8)).const_add (p^2)
  have hd : HasDerivAt (onsiteForce p)
      (p^2 + 3*(x^2-361)^4*(11*x^2-361)/19^8) x := by
    convert hw.mul (hasDerivAt_id x) using 1
    · funext y
      simp [onsiteForce, Pi.mul_apply, Pi.pow_apply]
    · simp [Pi.pow_apply]
      ring
  rw [hd.deriv]
  have ha : 0 < (x^2-361)^4 := by
    rw [show (x^2-361)^4 = (361-x^2)^4 by ring]
    exact pow_pos (sub_pos.mpr h361) _
  have hb : 0 < 11*x^2-361 := by linarith
  positivity

/-- Preferred representatives for the physical 224-by-390 sheet. -/
abbrev representative (x : Point) : Point := wrap x

theorem equilibrium_representative (l r : Bool) (x : Point) :
    equilibrium l r (representative x) = equilibrium l r x := by
  have he : wrap (representative x) = wrap x := by simp [representative, wrap, depth]
  unfold equilibrium
  rw [he]

private abbrev SheetIndex := Fin 224 × Fin 390

private def sheetIndex (x : Point) : SheetIndex :=
  (⟨(x.1 % 224).toNat, by omega⟩, ⟨(x.2 % 390).toNat, by omega⟩)

private def indexPoint (i : SheetIndex) : Point := ((i.1.val : ℤ), (i.2.val : ℤ))

private theorem index_representative (x : Point) : indexPoint (sheetIndex x) = representative x := by
  change (((x.1 % 224).toNat : ℤ), ((x.2 % 390).toNat : ℤ)) = (x.1 % 224, x.2 % 390)
  simp [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (224:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num : (390:ℤ) ≠ 0))]

private theorem finite_maximizer {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, ∀ j, f j ≤ f i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

private theorem nonneg_bond_of_max (f : Point → ℝ) (x : Point) (hm : ∀ y, f y ≤ f x) :
    0 ≤ bondLoad f x := by
  unfold bondLoad
  linarith only [hm (move x (-1) 0), hm (move x 1 0), hm (move x 0 (-1)), hm (move x 0 1),
    hm (move x (-1) (-1)), hm (move x (-1) 1), hm (move x 1 (-1)), hm (move x 1 1)]

private theorem bond_sub (a b : Point → ℝ) (x : Point) :
    bondLoad (fun y => a y-b y) x = bondLoad a x-bondLoad b x := by
  unfold bondLoad
  ring

/-- The axial preparation equation has a comparison principle whenever
both fields are represented on the same finite sheet. -/
theorem axial_comparison_finite {I : Type} [Fintype I] [Nonempty I]
    (index : Point → I) (site : I → Point) (p a b : Point → ℝ)
    (hap : ∀ x, a (site (index x)) = a x) (hbp : ∀ x, b (site (index x)) = b x)
    (har : ∀ x, a x ∈ Set.Icc 7 19) (hbr : ∀ x, b x ∈ Set.Icc 7 19)
    (hle : ∀ x, (p x^2 + 3*((a x)^2-361)^5/19^8)*a x + 2*bondLoad a x ≤
      (p x^2 + 3*((b x)^2-361)^5/19^8)*b x + 2*bondLoad b x) :
    ∀ x, a x ≤ b x := by
  classical
  intro x
  by_contra! hx
  let gap : Point → ℝ := fun y => a y-b y
  obtain ⟨i, hz⟩ := finite_maximizer (gap ∘ site)
  let z : Point := site i
  have hall (q : Point) : gap q ≤ gap z := by
    have hm := hz (index q)
    simpa only [Function.comp_apply, gap, hap, hbp, z] using hm
  have hstrict : b z < a z := by
    have hm := hall x
    change a x-b x ≤ a z-b z at hm
    linarith
  have hlocal := onsite_strict (p z) (hbr z) (har z) hstrict
  have hb := nonneg_bond_of_max gap z hall
  change 0 ≤ bondLoad (fun y => a y-b y) z at hb
  rw [bond_sub] at hb
  have hforce := hle z
  change onsiteForce _ _ + 2*bondLoad a z ≤ onsiteForce _ _ + 2*bondLoad b z at hforce
  linarith

/-- The scalar equation used to prepare the original live dark wall has
a comparison principle on its exact finite periodic sheet. -/
theorem axial_comparison (l r : Bool) (a b : Point → ℝ)
    (hap : ∀ x, a (representative x) = a x) (hbp : ∀ x, b (representative x) = b x)
    (har : ∀ x, a x ∈ Set.Icc 7 19) (hbr : ∀ x, b x ∈ Set.Icc 7 19)
    (hle : ∀ x, axialResidual l r a x ≤ axialResidual l r b x) :
    ∀ x, a x ≤ b x :=
  axial_comparison_finite sheetIndex indexPoint (matterAt l r) a b
    (fun x => by rw [index_representative, hap]) (fun x => by rw [index_representative, hbp])
    har hbr hle

theorem equilibrium_between_barriers (l r : Bool) (lo hi : Point → ℝ)
    (hlp : ∀ x, lo (representative x) = lo x) (hhp : ∀ x, hi (representative x) = hi x)
    (hlr : ∀ x, lo x ∈ Set.Icc 7 19) (hhr : ∀ x, hi x ∈ Set.Icc 7 19)
    (hl : ∀ x, axialResidual l r lo x ≤ 0) (hh : ∀ x, 0 ≤ axialResidual l r hi x) :
    ∀ x, lo x ≤ equilibrium l r x ∧ equilibrium l r x ≤ hi x := by
  have he (x : Point) : axialResidual l r (equilibrium l r) x = 0 := equilibrium_balanced l r x
  intro x
  exact ⟨axial_comparison l r lo _ hlp (equilibrium_representative l r)
      hlr (equilibrium_range l r) (fun z => (hl z).trans_eq (he z).symm) x,
    axial_comparison l r _ hi (equilibrium_representative l r) hhp
      (equilibrium_range l r) hhr (fun z => (he z).trans_le (hh z)) x⟩

/-- Integer force-sign checks clear the positive denominator without
truncating the twelfth-order well or the C19 spring. -/
theorem axial_scaled_force (l r : Bool) (n : Point → ℝ) (x : Point) (s : ℝ) (hs : s ≠ 0) :
    (19^8*s^11) * axialResidual l r (fun y => n y/s) x =
      (matterAt l r x ^ 2*n x+2*bondLoad n x)*19^8*s^10 +
        3*((n x)^2-361*s^2)^5*n x := by
  unfold axialResidual bondLoad
  field_simp
  ring


private theorem periodic_load (f : Point → ℂ)
    (hp : ∀ x, f (representative x) = f x) (x : Point) :
    bondLoad f (representative x) = bondLoad f x := by
  have hm (a b : ℤ) : f (move (representative x) a b) = f (move x a b) := by
    rw [← hp (move (representative x) a b), ← hp (move x a b)]
    rw [show representative (move (representative x) a b) =
      representative (move x a b) from wrap_move x a b]
  simp only [bondLoad, hp x, hm]

private theorem periodic_step (a b : Point → Cell ℂ)
    (ha : ∀ x, a (representative x) = a x)
    (hb : ∀ x, b (representative x) = b x) (x : Point) :
    step h a b (representative x) = step h a b x := by
  have hg := periodic_load (area ∘ b) (fun y => congrArg area (hb y)) x
  have hc := periodic_load (Cell.clock ∘ b) (fun y => congrArg Cell.clock (hb y)) x
  have hv := periodic_load (Cell.signal ∘ b) (fun y => congrArg Cell.signal (hb y)) x
  simp only [step, ha x, hb x, hg, hc, hv]

private theorem periodic_start (l r prior : Bool) (x : Point) :
    start l r prior (equilibrium l r) (representative x) =
      start l r prior (equilibrium l r) x := by
  have hd : depth (representative x) = depth x := by simp [representative, wrap, depth]
  simp only [start, equilibrium_representative, hd]
  change _ = _
  rw [show matterAt l r (representative x) = matterAt l r x from matter_wrap l r x]

/-- The measured flight genuinely lives on the finite periodic sheet. -/
theorem flight_representative (l r : Bool) (n : ℕ) (x : Point) :
    flight l r (equilibrium l r) n (representative x) =
      flight l r (equilibrium l r) n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact periodic_start l r true x
  | one => exact periodic_start l r false x
  | more n ih₀ ih₁ =>
    exact periodic_step _ _ ih₀ ih₁ x

end
end YoungInterference.LayeredWall
