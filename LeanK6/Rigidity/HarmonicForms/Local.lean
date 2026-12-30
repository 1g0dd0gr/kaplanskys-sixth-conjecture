/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.HarmonicForms.Cross
public import LeanK6.Rigidity.HarmonicForms.Net
public import Mathlib.Topology.Algebra.Support

@[expose] public section

set_option autoImplicit false

/-! §4.1. Bounds for the solutions of the equation with a large constant on
the whole space. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coefficients on the whole space with bounded derivatives. -/
structure Ample (A : W → W →L[ℝ] W) (Λ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ A
  bdd : ∀ k, ∃ M, 0 ≤ M ∧ Below k univ A M
  mild : Mild A univ Λ

/-- A solution with bounded derivatives, with the bound of the maximum principle. -/
structure Sol (A : W → W →L[ℝ] W) (κ t C₀ : ℝ) (h w : W → V) : Prop where
  smooth : ContDiff ℝ ∞ w
  bdd : ∀ k, ∃ M, Below k univ w M
  eq : ∀ x, t • w x - κ • lapl A w x = h x
  sup : ∀ M, (∀ x, ‖h x‖ ≤ M) → ∀ x, t*‖w x‖ ≤ C₀*M

/-- The least bound for the derivatives. -/
theorem exists_least {k : ℕ} {B : Set W} {f : W → V} (h : ∃ M, Below k B f M) :
    ∃ S, 0 ≤ S ∧ Below k B f S ∧ ∀ M, 0 ≤ M → Below k B f M → S ≤ M := by
  obtain ⟨M₀,hM₀⟩ := h
  have ne : {M | 0 ≤ M ∧ Below k B f M}.Nonempty :=
    ⟨|M₀|,abs_nonneg _,hM₀.mono le_rfl subset_rfl (le_abs_self _)⟩
  exact ⟨sInf {M | 0 ≤ M ∧ Below k B f M},Real.sInf_nonneg fun _ h => h.1,
    fun j hj x hx => le_csInf ne fun M hM => hM.2 j hj x hx,
    fun M M0 hM => csInf_le ⟨0,fun _ h => h.1⟩ ⟨M0,hM⟩⟩

theorem Sol.lapl_eq {A : W → W →L[ℝ] W} {κ t C₀ : ℝ} (hκ : 0 < κ) {h w : W → V}
    (s : Sol A κ t C₀ h w) (x : W) : lapl A w x = κ⁻¹ • (t • w x - h x) := by
  rw [← s.eq x,sub_sub_cancel,smul_smul,inv_mul_cancel₀ hκ.ne',one_smul]

/-- The bound of order `k+1` in terms of the bound of order `k`. -/
theorem sol_order {A : W → W →L[ℝ] W} {Λ : ℝ} (am : Ample A Λ) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (C₀ : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ h w : W → V, ContDiff ℝ ∞ h →
      Sol A κ t C₀ h w → ∀ H s, Below k univ h H → Below k univ w s →
        Below (k+1) univ w (ε*H+C*s) := by
  set ε' := min (1/2) (ε*κ/2)
  have pε' : 0 < ε' := by positivity
  obtain ⟨C,C0,hC⟩ := interior isOpen_univ subset_rfl one_pos
    (fun x _ => subset_univ _) am.smooth.contDiffOn am.mild am.bdd k ε' pε'
  refine ⟨ε*t+2*C,by positivity,fun h w sh sol H s hH hs => ?_⟩
  obtain ⟨S,S0,hS,least⟩ := exists_least (sol.bdd (k+1))
  have H0 := hH.nonneg (mem_univ 0)
  have s0 := hs.nonneg (mem_univ 0)
  have hF : Below k univ (lapl A w) (κ⁻¹*(t*s+H)) := by
    have h₁ := ((hs.smul isOpen_univ subset_rfl t sol.smooth.contDiffOn).sub isOpen_univ
      subset_rfl (sol.smooth.contDiffOn.const_smul t) sh.contDiffOn hH).smul isOpen_univ
        subset_rfl κ⁻¹ ((sol.smooth.contDiffOn.const_smul t).sub sh.contDiffOn)
    rw [abs_of_pos (inv_pos.mpr hκ),abs_of_pos ht] at h₁
    exact h₁.congr isOpen_univ subset_rfl fun x _ => sol.lapl_eq hκ x
  have key := least _ (by positivity) (hC V w sol.smooth.contDiffOn S _ s hS hF hs)
  have e₁ : ε'*S ≤ 1/2*S := mul_le_mul_of_nonneg_right (min_le_left _ _) S0
  have e₂ : ε'*(κ⁻¹*(t*s+H)) ≤ ε/2*(t*s+H) := by
    calc ε'*(κ⁻¹*(t*s+H)) ≤ ε*κ/2*(κ⁻¹*(t*s+H)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  exact hS.mono le_rfl subset_rfl (by
    have : ε'*(κ⁻¹*(t*s+H)+S) = ε'*(κ⁻¹*(t*s+H))+ε'*S := by ring
    rw [this] at key
    linarith)

/-- The first derivatives gain the square root of the constant. -/
theorem sol_first {A : W → W →L[ℝ] W} {Λ : ℝ} (am : Ample A Λ) {κ C₀ : ℝ} (hκ : 0 < κ)
    (hC₀ : 0 ≤ C₀) : ∃ C l, 0 ≤ C ∧ 1 ≤ l ∧ ∀ t, l ≤ t → ∀ h w : W → V, Sol A κ t C₀ h w →
      ∀ H, 0 ≤ H → (∀ x, ‖h x‖ ≤ H) → Below 1 univ w (C*H/√t) := by
  set n : ℝ := (finrank ℝ W : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have L0 := am.mild.nonneg
  set C := C₀+4*(κ⁻¹*(C₀+1))+(80*n+8)*C₀ with hC
  have κ0 : 0 < κ⁻¹ := inv_pos.mpr hκ
  have C0 : 0 ≤ C := by positivity
  refine ⟨C,(6*Λ*n+1)^2,C0,one_le_pow₀ (by
    have : 0 ≤ 6*Λ*n := by positivity
    linarith),fun t ht h w sol H H0 hH => ?_⟩
  have p₁ : 0 ≤ 6*Λ*n := by positivity
  have t1 : 1 ≤ t := (one_le_pow₀ (by linarith)).trans ht
  have t0 : 0 < t := one_pos.trans_le t1
  have q1 : 1 ≤ √t := Real.one_le_sqrt.mpr t1
  have q0 : 0 < √t := one_pos.trans_le q1
  have qq : √t*√t = t := Real.mul_self_sqrt t0.le
  have q2 : 6*Λ*n+1 ≤ √t := Real.le_sqrt_of_sq_le ht
  have b₀ : ∀ x, ‖w x‖ ≤ C₀*H/t := fun x => by
    rw [le_div_iff₀ t0,mul_comm]; exact sol.sup H hH x
  have b₁ : ∀ x, ‖lapl A w x‖ ≤ κ⁻¹*(C₀+1)*H := fun x => by
    rw [sol.lapl_eq hκ,norm_smul,Real.norm_eq_abs,abs_of_pos κ0,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) κ0.le
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0]
    have := sol.sup H hH x
    have := hH x
    linarith
  rw [← zero_add 1,below_succ,below_zero]
  have cmp : C₀*H/t ≤ C₀*H/√t := by
    refine div_le_div_of_nonneg_left (by positivity) q0 ?_
    nlinarith
  refine ⟨fun x _ => (b₀ x).trans (cmp.trans ?_),fun x _ => ?_⟩
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ H0) q0.le
    have : 0 ≤ (80*n+8)*C₀ := by positivity
    have : 0 ≤ 4*(κ⁻¹*(C₀+1)) := by positivity
    linarith
  · have small : 6*Λ*finrank ℝ W*(1/√t) ≤ 1 := by
      change 6*Λ*n*(1/√t) ≤ 1
      rw [mul_one_div,div_le_one q0]; linarith
    have g := gradient (am.mild.calm (c := x) (subset_univ _) small) (by positivity)
      (fun y _ => sol.smooth.contDiffAt.of_le (by norm_num)) sol.smooth.continuous.continuousOn
      (fun y _ => b₀ y) (fun y _ => b₁ y)
    refine g.trans ?_
    change 4*(1/√t)*(κ⁻¹*(C₀+1)*H)+(80*n+8)*(C₀*H/t)/(1/√t) ≤ _
    have e : (80*n+8)*(C₀*H/t)/(1/√t) = (80*n+8)*C₀*H/√t := by
      calc _ = (80*n+8)*C₀*H*(√t/t) := by field_simp
        _ = _ := by rw [Real.sqrt_div_self,div_eq_mul_inv]
    rw [e]
    have : C*H/√t = C₀*H/√t+4*(1/√t)*(κ⁻¹*(C₀+1)*H)+(80*n+8)*C₀*H/√t := by
      rw [hC]; field_simp
    rw [this]
    have : 0 ≤ C₀*H/√t := by positivity
    linarith

/-- The bounds of all orders for a fixed constant. -/
theorem sol_all {A : W → W →L[ℝ] W} {Λ : ℝ} (am : Ample A Λ) {κ t C₀ : ℝ} (hκ : 0 < κ)
    (ht : 0 < t) (hC₀ : 0 ≤ C₀) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ h w : W → V, ContDiff ℝ ∞ h →
      Sol A κ t C₀ h w → ∀ H, Below k univ h H → Below (k+1) univ w (C*H) := by
  induction k with
  | zero =>
    obtain ⟨C,C0,hC⟩ := sol_order (V := V) am hκ ht C₀ 0 one_pos
    refine ⟨1+C*(C₀/t),by positivity,fun h w sh sol H hH => ?_⟩
    have b : Below 0 univ w (C₀/t*H) := below_zero.mpr fun x _ => by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm]
      exact sol.sup H (fun y => hH.point (mem_univ y)) x
    exact (hC h w sh sol H _ hH b).mono le_rfl subset_rfl (le_of_eq (by ring))
  | succ k ih =>
    obtain ⟨D,D0,hD⟩ := ih
    obtain ⟨C,C0,hC⟩ := sol_order (V := V) am hκ ht C₀ (k+1) one_pos
    refine ⟨1+C*D,by positivity,fun h w sh sol H hH => ?_⟩
    have b := hD h w sh sol H (hH.mono (Nat.le_succ k) subset_rfl le_rfl)
    exact (hC h w sh sol H _ hH b).mono le_rfl subset_rfl (le_of_eq (by ring))

/-- The highest derivatives are controlled with a small constant. -/
theorem sol_top {A : W → W →L[ℝ] W} {Λ : ℝ} (am : Ample A Λ) {κ t C₀ : ℝ} (hκ : 0 < κ)
    (ht : 0 < t) (hC₀ : 0 ≤ C₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ h w : W → V,
      ContDiff ℝ ∞ h → Sol A κ t C₀ h w → ∀ H H', Below (k+1) univ h H → Below k univ h H' →
        Below (k+2) univ w (ε*H+C*H') := by
  obtain ⟨D,D0,hD⟩ := sol_all (V := V) am hκ ht hC₀ k
  obtain ⟨C,C0,hC⟩ := sol_order (V := V) am hκ ht C₀ (k+1) hε
  refine ⟨C*D,by positivity,fun h w sh sol H H' hH hH' => ?_⟩
  exact (hC h w sh sol H _ hH (hD h w sh sol H' hH')).mono le_rfl subset_rfl (le_of_eq (by ring))

/-- Scalar equations with these coefficients can be solved. -/
def Solvable (A : W → W →L[ℝ] W) : Prop :=
  ∀ t, 0 < t → ∀ h : W → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → ∃ w : W → ℝ,
    ContDiff ℝ ∞ w ∧ (∀ k, ∃ M, Below k univ w M) ∧ (∀ x, t*w x-lapl A w x = h x) ∧
      ∀ M, (∀ x, |h x| ≤ M) → ∀ x, t*|w x| ≤ M

/-- Vector valued equations are solved in coordinates. -/
theorem solve_vec [FiniteDimensional ℝ V] {A : W → W →L[ℝ] W} (S : Solvable A) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ κ, 0 < κ → ∀ t, 0 < t → ∀ h : W → V, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ w, Sol A κ t C₀ h w := by
  let b := Module.finBasis ℝ V
  let l : ∀ j, V →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  let e : ∀ j, ℝ →L[ℝ] V := fun j => (ContinuousLinearMap.id ℝ ℝ).smulRight (b j)
  have rep : ∀ v : V, ∑ j, e j (l j v) = v := fun v => b.sum_repr v
  refine ⟨∑ j, ‖e j‖*‖l j‖,Finset.sum_nonneg fun j _ => by positivity,fun κ hκ t ht h sh ch => ?_⟩
  have pt : 0 < t/κ := by positivity
  choose w sw bw ew mw using fun j => S (t/κ) pt (fun x => κ⁻¹*l j (h x))
    (contDiff_const.mul ((l j).contDiff.comp sh))
    ((ch.comp_left (g := l j) (map_zero _)).mul_left (f := fun _ => κ⁻¹))
  have sm : ∀ j, ContDiff ℝ ∞ fun x => e j (w j x) := fun j => (e j).contDiff.comp (sw j)
  refine ⟨fun x => ∑ j, e j (w j x),?_,?_,?_,?_⟩
  · exact ContDiff.sum fun j _ => sm j
  · intro k
    choose M hM using fun j => bw j k
    exact ⟨_,Below.sum isOpen_univ subset_rfl _ (fun j _ => (sm j).contDiffOn) fun j _ =>
      (hM j).map isOpen_univ subset_rfl (e j) (sw j).contDiffOn⟩
  · intro x
    have sum : ∀ s : Finset (Fin (finrank ℝ V)), lapl A (fun x => ∑ j ∈ s, e j (w j x)) x =
        ∑ j ∈ s, e j (lapl A (w j) x) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [lapl,tr₂]
        have : hess (fun _ : W => (0 : V)) x = 0 := by simp [hess]
        rw [this]; simp
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [Net.lapl_add ((sm j).contDiffAt.of_le (by norm_num))
          ((ContDiff.sum fun j _ => sm j).contDiffAt.of_le (by norm_num)),ih,
          Net.lapl_map (e j) ((sw j).contDiffAt.of_le (by norm_num))]
    rw [sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    conv_rhs => rw [← rep (h x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul,← map_smul,← map_sub]
    congr 1
    have := ew j x
    simp only [smul_eq_mul]
    calc t*w j x-κ*lapl A (w j) x = κ*(t/κ*w j x-lapl A (w j) x) := by field_simp
      _ = κ*(κ⁻¹*l j (h x)) := by rw [this]
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hκ.ne',one_mul]
  · intro M hM x
    have each : ∀ j, t*|w j x| ≤ ‖l j‖*M := fun j => by
      have := mw j (κ⁻¹*(‖l j‖*M)) (fun y => by
        rw [abs_mul,abs_of_pos (inv_pos.mpr hκ)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hκ).le
        exact ((l j).le_opNorm (h y)).trans
          (mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))) x
      have h₂ := mul_le_mul_of_nonneg_left this hκ.le
      calc t*|w j x| = κ*(t/κ*|w j x|) := by field_simp
        _ ≤ κ*(κ⁻¹*(‖l j‖*M)) := h₂
        _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hκ.ne',one_mul]
    calc t*‖∑ j, e j (w j x)‖ ≤ t*∑ j, ‖e j‖*|w j x| := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) ht.le
          exact (e j).le_opNorm (w j x)
      _ = ∑ j, ‖e j‖*(t*|w j x|) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, ‖e j‖*(‖l j‖*M) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (each j) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
