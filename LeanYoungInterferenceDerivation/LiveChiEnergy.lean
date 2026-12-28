/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/
import LeanYoungInterferenceDerivation.DarkScreenLimit

/-! # Energy and work of the exact illuminated V3.7 sheet -/
namespace YoungInterference.LiveChiEnergy

open SlitPlanar SlitSheet ExteriorScreen ExteriorStability LayeredFlightBudget
open Filter
open scoped BigOperators ComplexConjugate Topology

noncomputable section

def radialEnergy (q : Cell ℂ) : ℝ :=
  Stage1Native.FlatV37.radialWell 19 (LayeredWellProduct.density q.clock q.signal)

theorem radial_energy_nonneg (q : Cell ℂ) : 0 ≤ radialEnergy q := by
  unfold radialEnergy Stage1Native.FlatV37.radialWell
  positivity

/-- A local radial-energy cap supplies an actual transverse amplitude
cap even though the flat well has zero quadratic curvature at vacuum. -/
theorem transverse_sq_le_radial_energy (q : Cell ℂ) :
    ‖q.signal‖^2 ≤ 362+4*19^8*radialEnergy q := by
  have hv : ‖q.signal‖^2 ≤ LayeredWellProduct.density q.clock q.signal := by
    rw [← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_left (Complex.normSq_nonneg _)
  apply hv.trans
  by_cases h : LayeredWellProduct.density q.clock q.signal ≤ 362
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (radial_energy_nonneg q)))
  · let d := LayeredWellProduct.density q.clock q.signal-361
    have hd : 1 ≤ d := by dsimp [d]; linarith
    have hh : d ≤ d^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hd (by decide : 1 ≤ 6)
    have hV : 4*19^8*radialEnergy q = d^6 := by
      norm_num [radialEnergy, Stage1Native.FlatV37.radialWell, d]
      ring
    rw [hV]
    dsimp only [d] at hh
    linarith only [hh]

def liveTile (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : Tile s → Cell ℂ :=
  fun x => liveLayer s c n (tileRepresentative s x)

def bondEnergy (s : FixedScaleWall.Factor) (d : Tile s) (q : Tile s → Cell ℂ) : ℝ :=
  ∑ x, (Complex.normSq ((q x).clock-(q (x+d)).clock) +
    Complex.normSq ((q x).signal-(q (x+d)).signal) +
    Complex.normSq (area (q x)-area (q (x+d)))/361)

def positionEnergy (s : FixedScaleWall.Factor) (q : Tile s → Cell ℂ) : ℝ :=
  (∑ x, let m := LayeredWellProduct.density (q x).matter (q x).matterSide
        let r := LayeredWellProduct.density (q x).clock (q x).signal
        radialEnergy (q x)+m*r/2+m^2/4) +
    (4*bondEnergy s (1,0) q+4*bondEnergy s (0,1) q+
      bondEnergy s (1,1) q+bondEnergy s (1,-1) q)

def layerKinetic (s : FixedScaleWall.Factor) (a b : Tile s → Cell ℂ) : ℝ :=
  (∑ x, ∑ i : Fin 4, Complex.normSq (fields (b x) i-fields (a x) i))/(2*LayeredWall.h^2)

def centeredEnergy (s : FixedScaleWall.Factor) (a b : Tile s → Cell ℂ) : ℝ :=
  layerKinetic s a b+(positionEnergy s a+positionEnergy s b)/2

private theorem density_nonneg (u v : ℂ) : 0 ≤ LayeredWellProduct.density u v :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private theorem bond_energy_nonneg (s : FixedScaleWall.Factor) (d : Tile s) (q : Tile s → Cell ℂ) :
    0 ≤ bondEnergy s d q := by
  apply Finset.sum_nonneg
  intro x _
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (div_nonneg (Complex.normSq_nonneg _) (by norm_num))

theorem radial_sum_le_position (s : FixedScaleWall.Factor) (q : Tile s → Cell ℂ) :
    (∑ x, radialEnergy (q x)) ≤ positionEnergy s q := by
  unfold positionEnergy
  have hb (d : Tile s) := bond_energy_nonneg s d q
  have hsite : (∑ x, radialEnergy (q x)) ≤
      ∑ x, let m := LayeredWellProduct.density (q x).matter (q x).matterSide
           let r := LayeredWellProduct.density (q x).clock (q x).signal
           radialEnergy (q x)+m*r/2+m^2/4 := by
    apply Finset.sum_le_sum
    intro x _
    have hm := density_nonneg (q x).matter (q x).matterSide
    have hr := density_nonneg (q x).clock (q x).signal
    linarith only [mul_nonneg hm hr, sq_nonneg (LayeredWellProduct.density (q x).matter (q x).matterSide)]
  linarith only [hsite, hb (1,0), hb (0,1), hb (1,1), hb (1,-1)]

theorem radial_sum_le_centered_energy (s : FixedScaleWall.Factor) (a b : Tile s → Cell ℂ) :
    (∑ x, radialEnergy (b x)) ≤ 2*centeredEnergy s a b := by
  have hk : 0 ≤ layerKinetic s a b := by
    unfold layerKinetic
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => Complex.normSq_nonneg _))) (by positivity)
  have ha : 0 ≤ positionEnergy s a := (Finset.sum_nonneg (fun _ _ => radial_energy_nonneg _)).trans
    (radial_sum_le_position s a)
  unfold centeredEnergy
  linarith only [hk, ha, radial_sum_le_position s b]

private theorem centered_component_work (a b d g : ℂ)
    (h : d = 2*b-a-(1/16384 : ℂ)*g) :
    (Complex.normSq (d-b)-Complex.normSq (b-a))/(2*LayeredWall.h^2) =
      -(conj (d-a)*g).re/2 := by
  rw [h]
  norm_num [LayeredWall.h, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

def liveEnergy (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : ℝ :=
  centeredEnergy s (liveTile s c n) (liveTile s c (n+1))

def livePotentialWork (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : ℝ :=
  (∑ x : Tile s, ∑ i : Fin 4,
    (conj (fields (liveTile s c (n+2) x) i-fields (liveTile s c n x) i) *
      force (liveLayer s c (n+1)) (tileRepresentative s x) i).re)/2

def liveWorkDefect (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) : ℝ :=
  (positionEnergy s (liveTile s c (n+2))-positionEnergy s (liveTile s c n))/2 -
    livePotentialWork s c n

/-- The centered energy of the exact V3.7 time map has a work defect.
The force in the identity is the native force at the actual middle
layer, including both neighbor interactions. -/
theorem live_centered_energy_balance (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) :
    liveEnergy s c (n+1)-liveEnergy s c n = liveWorkDefect s c n := by
  have hk : layerKinetic s (liveTile s c (n+1)) (liveTile s c (n+2)) -
      layerKinetic s (liveTile s c n) (liveTile s c (n+1)) = -livePotentialWork s c n := by
    unfold layerKinetic livePotentialWork
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    have hstep : fields (liveTile s c (n+2) x) i =
        2*fields (liveTile s c (n+1) x) i-fields (liveTile s c n x) i-
          (1/16384 : ℂ)*force (liveLayer s c (n+1)) (tileRepresentative s x) i :=
      exact_force_step (liveLayer s c n) (liveLayer s c (n+1)) (tileRepresentative s x) i
    simpa only [neg_div] using centered_component_work _ _ _ _ hstep
  unfold liveEnergy liveWorkDefect centeredEnergy
  unfold layerKinetic at hk
  unfold layerKinetic
  linarith only [hk]

theorem live_energy_accumulated (s : FixedScaleWall.Factor) (c : Point → ℝ) (N : ℕ) :
    liveEnergy s c N = liveEnergy s c 0+∑ n ∈ Finset.range N, liveWorkDefect s c n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith only [live_centered_energy_balance s c N, ih]

/-- An averaged bound on centered energy controls the spatial RMS of
the live transverse field. A total energy bound need not control the
pointwise maximum independently of the number of sites. -/
theorem transverse_l2_of_live_energy (s : FixedScaleWall.Factor) (c : Point → ℝ) (n : ℕ) :
    (tileL2 s (fun x => (liveTile s c (n+1) x).signal))^2 ≤
      362*(224*390)*(s : ℝ)^2+8*19^8*liveEnergy s c n := by
  have hcard : (Fintype.card (Tile s) : ℝ) = (224*390)*(s : ℝ)^2 := by
    have h : Fintype.card (Tile s) = width s*depth s := by
      change Fintype.card (ZMod (width s) × ZMod (depth s)) = _
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
    rw [h]
    simp only [width, depth, Nat.cast_mul]
    ring
  have hr := radial_sum_le_centered_energy s (liveTile s c n) (liveTile s c (n+1))
  rw [tileL2_sq]
  calc
    _ ≤ ∑ x : Tile s, (362+4*19^8*radialEnergy (liveTile s c (n+1) x)) :=
      Finset.sum_le_sum fun _ _ => transverse_sq_le_radial_energy _
    _ = 362*(224*390)*(s : ℝ)^2+4*19^8*(∑ x, radialEnergy (liveTile s c (n+1) x)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      ring
    _ ≤ _ := by unfold liveEnergy; linarith only [hr]

theorem live_energy_budget_of_work (c : ℕ → Point → ℝ) (E D : ℝ)
    (hinit : ∀ n, liveEnergy n.succPNat (c n) 0 ≤ E*(n.succPNat : ℝ)^2)
    (hwork : ∀ n j, j < 7015*(n.succPNat : ℕ) →
      (∑ k ∈ Finset.range j, liveWorkDefect n.succPNat (c n) k) ≤ D*(n.succPNat : ℝ)^2) :
    ∀ n, (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), liveEnergy n.succPNat (c n) j) ≤
      (7015*(E+D))*(n.succPNat : ℝ)^3 := by
  intro n
  calc
    _ ≤ ∑ _ ∈ Finset.range (7015*(n.succPNat : ℕ)), (E+D)*(n.succPNat : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [live_energy_accumulated]
      linarith only [hinit n,hwork n j (Finset.mem_range.mp hj)]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring

/-- An energy budget proportional to the number of space-time cells
is sufficient to discard the dark part at the original raw screen.
The illuminated source and reciprocal area remain in the flight. -/
theorem dark_component_vanishes_of_live_energy_budget (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (E : ℝ) (hE : 0 ≤ E)
    (hbudget : ∀ n,
      (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), liveEnergy n.succPNat (c n) j) ≤
        E*(n.succPNat : ℝ)^3) :
    Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
      (DarkScreenLimit.darkWellSource n.succPNat (c n))) atTop (𝓝 0) := by
  let g := fun (n j : ℕ) (x : Tile n.succPNat) => -signal n.succPNat (c n) (j+1) (tileRepresentative n.succPNat x)
  let C : ℝ := 7015*362*(224*390)+8*19^8*E
  let M : ℝ := Real.sqrt (7015*C)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG (n : ℕ) :
      (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), tileL2 n.succPNat (g n j)) ≤
        M*(n.succPNat : ℝ)^2 := by
    let S := Finset.range (7015*(n.succPNat : ℕ))
    have hnorm (j : ℕ) : (tileL2 n.succPNat (g n j))^2 ≤
        362*(224*390)*(n.succPNat : ℝ)^2+8*19^8*liveEnergy n.succPNat (c n) j := by
      simpa only [tileL2_sq, g, signal, Function.comp_apply, norm_neg, liveTile] using
        transverse_l2_of_live_energy n.succPNat (c n) j
    have hsum : (∑ j ∈ S, (tileL2 n.succPNat (g n j))^2) ≤ C*(n.succPNat : ℝ)^3 := by
      calc
        _ ≤ ∑ j ∈ S, (362*(224*390)*(n.succPNat : ℝ)^2+8*19^8*liveEnergy n.succPNat (c n) j) :=
          Finset.sum_le_sum (fun j _ => hnorm j)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h := hbudget n
          simp only [S, Finset.card_range, Nat.cast_mul, Nat.cast_ofNat]
          unfold C
          have hscaled := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8*19^8 by norm_num)
          convert add_le_add_left hscaled (7015*362*(224*390)*(n.succPNat : ℝ)^3) using 1 <;> ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ))
      (fun j => tileL2 n.succPNat (g n j))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => tileL2_nonneg _ _)) (by positivity)).mp
    refine hcs.trans ?_
    calc
      (S.card : ℝ)*(∑ j ∈ S, (tileL2 n.succPNat (g n j))^2) ≤ (S.card : ℝ)*(C*(n.succPNat : ℝ)^3) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [mul_pow, show M^2 = 7015*C from Real.sq_sqrt (by positivity)]
        simp only [S, Finset.card_range, Nat.cast_mul]
        ring
  have h := DarkScreenLimit.dark_source_vanishes_of_accumulated_l2 c hlo hhi hb hp y g M hG
  refine h.congr' (Eventually.of_forall fun n => ?_)
  congr 1
  exact DarkScreenLimit.native_dark_tile_source n.succPNat (c n) (hp n)

theorem restoring_limit_iff_illuminated_of_live_energy_budget (c : ℕ → Point → ℝ)
    (hlo : ∀ n x, 7 ≤ c n x) (hhi : ∀ n x, c n x ≤ 19)
    (hb : ∀ n, FixedScaleWall.AxiallyBalanced n.succPNat (c n))
    (hp : ∀ n x, c n (FixedScaleWall.wrap n.succPNat x) = c n x)
    (y : ℤ) (E : ℝ) (hE : 0 ≤ E)
    (hbudget : ∀ n,
      (∑ j ∈ Finset.range (7015*(n.succPNat : ℕ)), liveEnergy n.succPNat (c n) j) ≤
        E*(n.succPNat : ℝ)^3) (L : ℂ) :
    Tendsto (fun n : ℕ => (screenContributions n.succPNat (c n) y 71).restoring) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ => driveRecord n.succPNat y (depthMask n.succPNat 71)
        (DarkScreenLimit.illuminatedWellSource n.succPNat (c n))) atTop (𝓝 L) := by
  simpa only [screenContributions] using
    DarkScreenLimit.native_restoring_limit_iff_of_dark_vanishes c y L
      (dark_component_vanishes_of_live_energy_budget c hlo hhi hb hp y E hE hbudget)

/-- Homogeneous transverse data with empty matter are an exact reduction
at the same native time step. -/
def homogeneous (v : ℝ) : Point → Cell ℂ := fun _ => ⟨0,0,0,v⟩

def homogeneousNext (a b : ℝ) : ℝ :=
  (2-LayeredWall.h^2*LayeredWellProduct.well (b^2))*b-a

theorem homogeneous_exact_step (a b : ℝ) :
    LayeredWall.step LayeredWall.h (homogeneous a) (homogeneous b) =
      homogeneous (homogeneousNext a b) := by
  funext x
  unfold LayeredWall.step homogeneousNext homogeneous LayeredWellProduct.well
  norm_num [area, bondLoad, Complex.normSq_ofReal, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div]
  ring

def homogeneousEnergy (a b : ℝ) : ℝ :=
  (b-a)^2/(2*LayeredWall.h^2) + (radialEnergy (homogeneous a (0,0))+
    radialEnergy (homogeneous b (0,0)))/2

/-- Even a spatially constant orbit near the vacuum provides a
counterexample to exact conservation of trapezoidal centered energy. -/
theorem centered_energy_is_not_conserved :
    homogeneousEnergy 18 19 < homogeneousEnergy 19 (homogeneousNext 18 19) := by
  norm_num [homogeneousEnergy, homogeneousNext, LayeredWall.h, radialEnergy, homogeneous,
    Stage1Native.FlatV37.radialWell, LayeredWellProduct.well, LayeredWellProduct.density,
    Complex.normSq_ofReal]

theorem homogeneous_escape_step (a b : ℝ) (ha : |a| ≤ |b|) (hb : 38 ≤ |b|) :
    2*|b| ≤ |homogeneousNext a b| := by
  have hsq : (38:ℝ)^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 38) hb 2
  have hp : (1083:ℝ)^5 ≤ (b^2-361)^5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hsq]) 5
  have hcoeff : 5 ≤ LayeredWall.h^2*LayeredWellProduct.well (b^2) := by
    norm_num [LayeredWall.h, LayeredWellProduct.well] at hp ⊢
    linarith only [hp]
  have hmul := mul_le_mul_of_nonneg_right (show 3 ≤ -(2-LayeredWall.h^2*
    LayeredWellProduct.well (b^2)) by linarith only [hcoeff]) (abs_nonneg b)
  have htri := abs_sub_abs_le_abs_sub ((2-LayeredWall.h^2*LayeredWellProduct.well (b^2))*b) a
  rw [abs_mul, abs_of_nonpos (by linarith only [hcoeff])] at htri
  unfold homogeneousNext
  linarith only [htri, hmul, ha]

def homogeneousHistory : ℕ → ℝ
  | 0 => 38
  | 1 => 38
  | n+2 => homogeneousNext (homogeneousHistory n) (homogeneousHistory (n+1))

theorem homogeneous_history_uses_native (n : ℕ) :
    LayeredWall.history LayeredWall.h (homogeneous 38) (homogeneous 38) n =
      homogeneous (homogeneousHistory n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [LayeredWall.history, homogeneousHistory, h₀, h₁, homogeneous_exact_step]

/-- Large transverse data can escape at the same native step. This is
an obstruction to a bound from the restoring sign alone. -/
theorem homogeneous_escape (n : ℕ) : 38*2^n ≤ |homogeneousHistory (n+1)| := by
  have h (j : ℕ) : |homogeneousHistory j| ≤ |homogeneousHistory (j+1)| ∧
      38*2^j ≤ |homogeneousHistory (j+1)| := by
    induction j with
    | zero => norm_num [homogeneousHistory]
    | succ j ih =>
      have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have hb : 38 ≤ |homogeneousHistory (j+1)| := by linarith only [hpow, ih.2]
      have hn := homogeneous_escape_step _ _ ih.1 hb
      change 2*|homogeneousHistory (j+1)| ≤ |homogeneousHistory (j+2)| at hn
      constructor
      · linarith only [hn, abs_nonneg (homogeneousHistory (j+1))]
      · rw [pow_succ]
        linarith only [hn, ih.2]
  exact (h n).2

end
end YoungInterference.LiveChiEnergy
