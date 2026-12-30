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

public import LeanK6.SphereIntegrality.HarmonicMaps.Core

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Norms near a given norm

An orthogonal basis can be changed by smaller vectors (`move_basis`). So all
norms near a norm are split by the direct sum of its classes of weights
modulo the logarithms of the values of the field (`classes`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum Metric

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

/-- An orthogonal basis can be changed by vectors of smaller norm. -/
theorem move_basis (b : Basis (Fin n) K W) (u : Fin n → ℝ) (d : Fin n → W) (h : ∀ i, wnorm b u (d i-b i) < Real.exp (u i)) :
    ∃ e : Basis (Fin n) K W, (∀ i, e i = d i) ∧ wnorm b u = wnorm e u := by
  have key (c : Fin n → K) : wnorm b u (∑ i, c i • d i) = ⨆ i, ‖c i‖*Real.exp (u i) := by
    by_cases c0 : c = 0
    · subst c0
      simp [wnorm_zero]
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! no
      exact c0 (funext no)
    have ne : Nonempty (Fin n) := ⟨j⟩
    rw [← wnorm_comb b u c]
    have M0 : 0 < wnorm b u (∑ i, c i • b i) := by
      rw [wnorm_comb]
      exact (mul_pos (norm_pos_iff.mpr hj) (Real.exp_pos _)).trans_le
        (le_ciSup (f := fun i => ‖c i‖*Real.exp (u i)) (Set.finite_range _).bddAbove j)
    have t (i) : wnorm b u (c i • (d i-b i)) < wnorm b u (∑ i, c i • b i) := by
      by_cases z : c i = 0
      · rwa [z, zero_smul, wnorm_zero]
      · rw [wnorm_smul, wnorm_comb]
        exact (mul_lt_mul_of_pos_left (h i) (norm_pos_iff.mpr z)).trans_le
          (le_ciSup (f := fun i => ‖c i‖*Real.exp (u i)) (Set.finite_range _).bddAbove i)
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => wnorm b u (c i • (d i-b i))) univ_nonempty
    have s : wnorm b u (∑ i, c i • (d i-b i)) < wnorm b u (∑ i, c i • b i) :=
      (wnorm_sum_le b u _ _ (wnorm_nonneg _ _ _) fun i hi => hm i hi).trans_lt (t m)
    have := wnorm_add_eq b u s
    rwa [← sum_add_distrib, sum_congr rfl fun i _ => by rw [← smul_add, add_sub_cancel]] at this
  have li : LinearIndependent K d := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have := key c
    rw [hc, wnorm_zero] at this
    have le := le_ciSup (f := fun i => ‖c i‖*Real.exp (u i)) (Set.finite_range _).bddAbove i
    rw [← this] at le
    by_contra z
    exact absurd le (not_le.mpr (mul_pos (norm_pos_iff.mpr z) (Real.exp_pos _)))
  have fd : FiniteDimensional K W := b.finiteDimensional_of_finite
  let e := basisOfLinearIndependentOfCardEqFinrank' d li (by rw [finrank_eq_card_basis b])
  have he (i) : e i = d i := by simp [e, basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨e, he, wnorm_eq_of e u fun c => by simp only [he, key]⟩

/-- The values of a proper field do not accumulate from below at a positive number. -/
theorem value_gap [ProperSpace K] (r : ℝ) : ∃ θ : ℝ, θ < 1 ∧ 0 < θ ∧ ∀ x : K, ‖x‖*Real.exp r < 1 → ‖x‖*Real.exp r ≤ θ := by
  let S : Set K := ball 0 (Real.exp (-r))
  have c : IsCompact S := by
    have cl : IsClosed S := IsUltrametricDist.isClosed_ball 0 _
    exact (isCompact_closedBall (0 : K) (Real.exp (-r))).of_isClosed_subset cl ball_subset_closedBall
  obtain ⟨m, hm, max⟩ := c.exists_isMaxOn ⟨0, mem_ball_self (Real.exp_pos _)⟩ continuous_norm.continuousOn
  have mem (x : K) : x ∈ S ↔ ‖x‖*Real.exp r < 1 := by
    rw [mem_ball_zero_iff, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
  refine ⟨Max.max (‖m‖*Real.exp r) (1/2), max_lt ((mem m).mp hm) (by norm_num), by positivity, fun x hx => ?_⟩
  exact (mul_le_mul_of_nonneg_right (max ((mem x).mpr hx)) (Real.exp_pos _).le).trans (le_max_left _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All norms near a norm are split by the classes of its weights. -/
theorem classes [ProperSpace K] (b : Basis (Fin n) K W) (u : Fin n → ℝ) (c : Fin n → ι)
    (hc : ∀ i j, c i ≠ c j → ∀ x : K, x ≠ 0 → Real.log ‖x‖ ≠ u i-u j) :
    ∃ ε > 0, ∀ x : Bld K W n, dist x (Bld.pt b u) ≤ ε →
      ∃ (e : Basis (Fin n) K W) (w : Fin n → ℝ), x.val = wnorm e w ∧
        ∀ i, ∃ a, e i ∈ Submodule.span K (b '' {j | c j = a}) := by
  classical
  -- the common gap
  obtain ⟨θ, θ1, θ0, hθ⟩ : ∃ θ : ℝ, θ < 1 ∧ 0 < θ ∧ ∀ i j, ∀ x : K, ‖x‖*Real.exp (u i-u j) < 1 → ‖x‖*Real.exp (u i-u j) ≤ θ := by
    choose θ h₁ h₀ h using fun p : Fin n × Fin n => value_gap (K := K) (u p.1-u p.2)
    rcases isEmpty_or_nonempty (Fin n) with em | ne
    · exact ⟨1/2, by norm_num, by norm_num, fun i => em.elim i⟩
    obtain ⟨m, -, hm⟩ := exists_max_image univ θ univ_nonempty
    exact ⟨θ m, h₁ m, h₀ m, fun i j x hx => (h (i, j) x hx).trans (hm (i, j) (mem_univ _))⟩
  let ε := -Real.log θ/4
  have ε0 : 0 < ε := by have := Real.log_neg θ0 θ1; simp only [ε]; linarith
  refine ⟨ε, ε0, fun x hx => ?_⟩
  obtain ⟨F, w, s, h, h'⟩ := Bld.exists_common x (Bld.pt b u)
  have hs : wnorm b u = wnorm F s := congrArg Subtype.val h'
  -- the leading class of a vector of the frame
  have lead (i) : ∃ a, wnorm b u (∑ j ∈ univ.filter (fun j => c j = a), b.repr (F i) j • b j-F i) ≤ θ*Real.exp (s i) := by
    have ne : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨m, hm⟩ := exists_coord b u (F i)
    have v : wnorm b u (F i) = Real.exp (s i) := by rw [hs, wnorm_basis]
    rw [v] at hm
    have m0 : b.repr (F i) m ≠ 0 := by
      intro z
      rw [z, norm_zero, zero_mul] at hm
      exact (Real.exp_pos _).ne' hm
    refine ⟨c m, ?_⟩
    have e : ∑ j ∈ univ.filter (fun j => c j = c m), b.repr (F i) j • b j-F i =
        ∑ j ∈ univ.filter (fun j => ¬c j = c m), (-b.repr (F i) j) • b j := by
      have t := sum_filter_add_sum_filter_not univ (fun j => c j = c m) fun j => b.repr (F i) j • b j
      rw [b.sum_repr] at t
      simp only [neg_smul, sum_neg_distrib]
      rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq]
      exact t
    rw [e]
    refine wnorm_sum_le b u _ _ (by positivity) fun j hj => ?_
    have cj : c j ≠ c m := (mem_filter.mp hj).2
    rw [wnorm_smul, norm_neg, wnorm_basis]
    by_cases z : b.repr (F i) j = 0
    · rw [z, norm_zero, zero_mul]; positivity
    have le := coord_le b u (F i) j
    rw [v, hm] at le
    have p : 0 < ‖b.repr (F i) m‖ := norm_pos_iff.mpr m0
    have q : ‖b.repr (F i) j*(b.repr (F i) m)⁻¹‖*Real.exp (u j-u m)*(‖b.repr (F i) m‖*Real.exp (u m)) =
        ‖b.repr (F i) j‖*Real.exp (u j) := by
      rw [norm_mul, norm_inv, Real.exp_sub]
      field_simp
    have le1 : ‖b.repr (F i) j*(b.repr (F i) m)⁻¹‖*Real.exp (u j-u m) ≤ 1 := by
      rw [← q] at le
      by_contra! no
      exact absurd le (not_le.mpr (lt_mul_of_one_lt_left (by positivity) no))
    have lt1 : ‖b.repr (F i) j*(b.repr (F i) m)⁻¹‖*Real.exp (u j-u m) < 1 := by
      refine lt_of_le_of_ne le1 fun eq => ?_
      have x0 : b.repr (F i) m*(b.repr (F i) j)⁻¹ ≠ 0 := mul_ne_zero m0 (inv_ne_zero z)
      refine hc j m cj _ x0 ?_
      have : ‖b.repr (F i) m*(b.repr (F i) j)⁻¹‖ = Real.exp (u j-u m) := by
        rw [norm_mul, norm_inv] at eq ⊢
        have := norm_pos_iff.mpr z
        field_simp at eq ⊢
        linarith
      rw [this, Real.log_exp]
    have := mul_le_mul_of_nonneg_right (hθ j m _ lt1) (by positivity : 0 ≤ ‖b.repr (F i) m‖*Real.exp (u m))
    rwa [q, ← hm] at this
  choose a ha using lead
  have hd : dist x (Bld.pt b u) ≤ ε := hx
  have hx' : x.val = wnorm F w := congrArg Subtype.val h
  have wi (i) : |w i-s i| ≤ ε := by
    have := Real.abs_le_sqrt (single_le_sum (f := fun i => (s i-w i)^2) (fun i _ => sq_nonneg _) (mem_univ i))
    rw [← Bld.dist_pt F, ← h, ← h', abs_sub_comm] at this
    exact this.trans hd
  obtain ⟨e, he, eq⟩ := move_basis F w (fun i => ∑ j ∈ univ.filter (fun j => c j = a i), b.repr (F i) j • b j) fun i => by
    rw [← hx']
    have t := (Bld.val_le x (Bld.pt b u) (∑ j ∈ univ.filter (fun j => c j = a i), b.repr (F i) j • b j-F i)).trans
      (mul_le_mul (Real.exp_le_exp.mpr hd) (ha i) (wnorm_nonneg _ _ _) (Real.exp_pos _).le)
    refine t.trans_lt ?_
    have θe : θ = Real.exp (-(4*ε)) := by
      rw [show -(4*ε) = Real.log θ by simp only [ε]; ring, Real.exp_log θ0]
    rw [θe, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
    linarith [(abs_le.mp (wi i)).1]
  refine ⟨e, w, hx'.trans eq, fun i => ⟨a i, ?_⟩⟩
  rw [he]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (mem_filter.mp hj).2, rfl⟩)

end HarmonicMaps
