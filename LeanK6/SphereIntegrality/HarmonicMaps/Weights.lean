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

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Norms split by a basis

`wnorm b u` is the norm on a vector space over an ultrametric field with
orthogonal basis `b` and logarithmic weights `u`. Two bases which split one
norm have the same weights up to a permutation and the sizes of the entries
of the change of basis (`match_bases`). Two split norms are split by one
basis (`common`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {W : Type*} [AddCommGroup W] [Module K W] {ι : Type*} [Fintype ι]

/-- The norm with the orthogonal basis `b` and the logarithmic weights `u`. -/
def wnorm (b : Basis ι K W) (u : ι → ℝ) (v : W) : ℝ := ⨆ i, ‖b.repr v i‖*Real.exp (u i)

omit [Fintype ι] in
theorem norm_sum_le_of {κ : Type*} (s : Finset κ) (f : κ → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k ∈ s, ‖f k‖ ≤ c) : ‖∑ k ∈ s, f k‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty, norm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

section Basic
variable (b : Basis ι K W) (u : ι → ℝ)

theorem coord_le (v : W) (i : ι) : ‖b.repr v i‖*Real.exp (u i) ≤ wnorm b u v :=
  le_ciSup (f := fun i => ‖b.repr v i‖*Real.exp (u i)) (Set.finite_range _).bddAbove i

theorem wnorm_nonneg (v : W) : 0 ≤ wnorm b u v := Real.iSup_nonneg fun _ => by positivity

theorem wnorm_le {v : W} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖b.repr v i‖*Real.exp (u i) ≤ c) :
    wnorm b u v ≤ c := Real.iSup_le h hc

theorem exists_coord [Nonempty ι] (v : W) : ∃ i, wnorm b u v = ‖b.repr v i‖*Real.exp (u i) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖b.repr v i‖*Real.exp (u i))
  exact ⟨i, hi.symm⟩

theorem wnorm_zero : wnorm b u 0 = 0 :=
  le_antisymm (wnorm_le b u le_rfl fun i => by simp) (wnorm_nonneg b u 0)

theorem wnorm_pos {v : W} (hv : v ≠ 0) : 0 < wnorm b u v := by
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  exact (mul_pos (norm_pos_iff.mpr hi) (Real.exp_pos _)).trans_le (coord_le b u v i)

theorem wnorm_basis (i : ι) : wnorm b u (b i) = Real.exp (u i) := by
  classical
  refine le_antisymm (wnorm_le b u (Real.exp_pos _).le fun j => ?_) ?_
  · rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h, norm_one, one_mul]
    · rw [norm_zero, zero_mul]; exact (Real.exp_pos _).le
  · have := coord_le b u (b i) i
    rwa [Basis.repr_self, Finsupp.single_eq_same, norm_one, one_mul] at this

theorem wnorm_smul (a : K) (v : W) : wnorm b u (a • v) = ‖a‖*wnorm b u v := by
  unfold wnorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1; funext i
  rw [map_smul, smul_apply, smul_eq_mul, norm_mul, mul_assoc]

theorem wnorm_add_le (v w : W) : wnorm b u (v+w) ≤ max (wnorm b u v) (wnorm b u w) := by
  refine wnorm_le b u ((wnorm_nonneg b u v).trans (le_max_left _ _)) fun i => ?_
  rw [map_add, add_apply]
  rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max (b.repr v i) (b.repr w i)) with h | h
  · exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
      ((coord_le b u v i).trans (le_max_left _ _))
  · exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
      ((coord_le b u w i).trans (le_max_right _ _))

theorem wnorm_neg (v : W) : wnorm b u (-v) = wnorm b u v := by
  rw [← neg_one_smul K v, wnorm_smul, norm_neg, norm_one, one_mul]

theorem wnorm_sum_le {κ : Type*} (s : Finset κ) (f : κ → W) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k ∈ s, wnorm b u (f k) ≤ c) : wnorm b u (∑ k ∈ s, f k) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, wnorm_zero]; exact hc
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (wnorm_add_le b u _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

/-- A smaller perturbation does not change the norm. -/
theorem wnorm_add_eq {v w : W} (h : wnorm b u w < wnorm b u v) : wnorm b u (v+w) = wnorm b u v := by
  refine le_antisymm ((wnorm_add_le b u v w).trans (max_le le_rfl h.le)) ?_
  by_contra lt
  rw [not_le] at lt
  have := wnorm_add_le b u (v+w) (-w)
  rw [add_neg_cancel_right, wnorm_neg] at this
  exact absurd this (not_le.mpr (max_lt lt h))

/-- To recognize a split norm it is enough to know it on the combinations of
the basis. -/
theorem wnorm_eq_of {N : W → ℝ} (h : ∀ c : ι → K, N (∑ i, c i • b i) = ⨆ i, ‖c i‖*Real.exp (u i)) :
    N = wnorm b u := by
  funext v
  have := h (b.repr v)
  rwa [b.sum_repr] at this

theorem wnorm_comb (c : ι → K) : wnorm b u (∑ i, c i • b i) = ⨆ i, ‖c i‖*Real.exp (u i) := by
  unfold wnorm
  congr 1; funext i
  rw [b.repr_sum_self]
end Basic

section Match
variable [DecidableEq ι]

theorem det_le (A : Matrix ι ι K) : ∃ π : Equiv.Perm ι, ‖A.det‖ ≤ ∏ i, ‖A (π i) i‖ := by
  rw [Matrix.det_apply]
  obtain ⟨π, -, h⟩ := exists_max_image (Finset.univ : Finset (Equiv.Perm ι))
    (fun π => ‖Equiv.Perm.sign π • ∏ i, A (π i) i‖) ⟨1, mem_univ _⟩
  refine ⟨π, (norm_sum_le_of _ _ (norm_nonneg _) h).trans (le_of_eq ?_)⟩
  rw [← norm_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> rw [e] <;> simp

/-- Two bases which split one norm have the same weights up to the entries of
the change of basis along a permutation. -/
theorem match_bases (b e : Basis ι K W) (u w : ι → ℝ) (h : wnorm b u = wnorm e w) :
    ∃ π : Equiv.Perm ι, ∀ i, b.repr (e i) (π i) ≠ 0 ∧
      w i = Real.log ‖b.repr (e i) (π i)‖+u (π i) := by
  let A := b.toMatrix e
  let B := e.toMatrix b
  have AB : A*B = 1 := b.toMatrix_mul_toMatrix_flip e
  obtain ⟨π, hπ⟩ := det_le A
  obtain ⟨τ, hτ⟩ := det_le B
  let f (i : ι) : ℝ := ‖A (π i) i‖*Real.exp (u (π i))*Real.exp (-w i)
  let g (i : ι) : ℝ := ‖B (τ i) i‖*Real.exp (w (τ i))*Real.exp (-u i)
  have f0 (i) : 0 ≤ f i := by positivity
  have g0 (i) : 0 ≤ g i := by positivity
  have f1 (i) : f i ≤ 1 := by
    have := coord_le b u (e i) (π i)
    rw [h, wnorm_basis] at this
    calc f i ≤ Real.exp (w i)*Real.exp (-w i) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have g1 (i) : g i ≤ 1 := by
    have := coord_le e w (b i) (τ i)
    rw [← h, wnorm_basis] at this
    calc g i ≤ Real.exp (u i)*Real.exp (-u i) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have pf : ∏ i, f i = (∏ i, ‖A (π i) i‖)*Real.exp (∑ i, u i-∑ i, w i) := by
    simp only [f, prod_mul_distrib, ← Real.exp_sum]
    rw [Equiv.sum_comp π u, mul_assoc, ← Real.exp_add, sum_neg_distrib, sub_eq_add_neg]
  have pg : ∏ i, g i = (∏ i, ‖B (τ i) i‖)*Real.exp (∑ i, w i-∑ i, u i) := by
    simp only [g, prod_mul_distrib, ← Real.exp_sum]
    rw [Equiv.sum_comp τ w, mul_assoc, ← Real.exp_add, sum_neg_distrib, sub_eq_add_neg]
  have one : 1 ≤ (∏ i, f i)*∏ i, g i := by
    rw [pf, pg, mul_mul_mul_comm, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]
    calc (1 : ℝ) = ‖A.det‖*‖B.det‖ := by rw [← norm_mul, ← Matrix.det_mul, AB, Matrix.det_one, norm_one]
      _ ≤ _ := mul_le_mul hπ hτ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
  have F : 1 ≤ ∏ i, f i := by
    refine one.trans (mul_le_of_le_one_right (prod_nonneg fun i _ => f0 i) ?_)
    exact prod_le_one₀ (fun i _ => g0 i) fun i _ => g1 i
  refine ⟨π, fun i => ?_⟩
  have fi : f i = 1 := by
    refine le_antisymm (f1 i) (F.trans ?_)
    rw [← mul_prod_erase univ f (mem_univ i)]
    exact mul_le_of_le_one_right (f0 i) (prod_le_one₀ (fun i _ => f0 i) fun i _ => f1 i)
  have ne : A (π i) i ≠ 0 := by
    intro z
    simp only [f, z, norm_zero, zero_mul] at fi
    exact zero_ne_one fi
  refine ⟨ne, ?_⟩
  have := congrArg Real.log fi
  rw [Real.log_one, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr ne) (Real.exp_ne_zero _))
    (Real.exp_ne_zero _), Real.log_mul (norm_ne_zero_iff.mpr ne) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at this
  change w i = Real.log ‖A (π i) i‖+u (π i)
  linarith
end Match

section Common

/-- The hyperplane which is orthogonal to a member of the basis. -/
theorem cut {n : ℕ} (b : Basis (Fin (n+1)) K W) (u : Fin (n+1) → ℝ) (ξ : W →ₗ[K] K) (j : Fin (n+1))
    {t : ℝ} (ht : 0 < t) (h : ∀ i, ‖ξ (b i)‖*t ≤ Real.exp (u i)) (hj : ‖ξ (b j)‖*t = Real.exp (u j)) :
    ∃ x : Basis (Fin n) K (LinearMap.ker ξ), ∀ v : LinearMap.ker ξ,
      wnorm b u v = wnorm x (u ∘ j.succAbove) v := by
  have ne : ξ (b j) ≠ 0 := by
    intro z
    rw [z, norm_zero, zero_mul] at hj
    exact (Real.exp_pos _).ne hj
  have ex (v : W) : ξ v = b.repr v j*ξ (b j)+∑ i, b.repr v (j.succAbove i)*ξ (b (j.succAbove i)) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, Fin.sum_univ_succAbove _ j]
    simp only [map_smul, smul_eq_mul]
  let φ : LinearMap.ker ξ →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (b.coord (j.succAbove i)).comp (LinearMap.ker ξ).subtype
  have φa (v i) : φ v i = b.repr v (j.succAbove i) := rfl
  have inj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun v hv => Subtype.ext ?_
    have z (i) : b.repr v (j.succAbove i) = 0 := congrFun hv i
    have := ex v
    rw [show ξ v = 0 from v.property] at this
    simp only [z, zero_mul, sum_const_zero, add_zero] at this
    have zj := (mul_eq_zero.mp this.symm).resolve_right ne
    refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
    rcases Fin.eq_self_or_eq_succAbove j i with e | ⟨i', e⟩
    · rw [e]; exact zj
    · rw [e]; exact z i'
  have sur : Function.Surjective φ := by
    intro c
    let w : W := ∑ i, c i • b (j.succAbove i)
    let v : W := w-(ξ w/ξ (b j)) • b j
    have hv : ξ v = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
    refine ⟨⟨v, hv⟩, funext fun i => ?_⟩
    rw [φa]
    change b.repr v (j.succAbove i) = c i
    classical
    simp only [v, w, map_sub, map_sum, map_smul, Basis.repr_self]
    rw [sub_apply, sum_apply]
    simp only [smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [ite_eq_right (Fin.succAbove_ne j i), sub_zero]
    simp
  let x : Basis (Fin n) K (LinearMap.ker ξ) := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨inj, sur⟩)
  have xr (v i) : x.repr v i = b.repr v (j.succAbove i) := by
    rw [Basis.ofEquivFun_repr_apply]; rfl
  refine ⟨x, fun v => le_antisymm (wnorm_le b u (wnorm_nonneg _ _ _) fun i => ?_)
    (wnorm_le x _ (wnorm_nonneg _ _ _) fun i => ?_)⟩
  · have low (i) : ‖b.repr v (j.succAbove i)‖*Real.exp (u (j.succAbove i)) ≤
        wnorm x (u ∘ j.succAbove) v := by
      have := coord_le x (u ∘ j.succAbove) v i
      rwa [xr] at this
    rcases Fin.eq_self_or_eq_succAbove j i with e | ⟨i', e⟩
    · subst e
      have := ex v
      rw [show ξ v = 0 from v.property] at this
      have eq : b.repr v i*ξ (b i) = -∑ k, b.repr v (i.succAbove k)*ξ (b (i.succAbove k)) :=
        eq_neg_of_add_eq_zero_left this.symm
      rw [← hj, ← mul_assoc, ← norm_mul, eq, norm_neg, ← le_div_iff₀ ht]
      refine norm_sum_le_of _ _ (div_nonneg (wnorm_nonneg _ _ _) ht.le) fun k _ => ?_
      rw [le_div_iff₀ ht, norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans (low k)
    · rw [e]; exact low i'
  · rw [xr]; exact coord_le b u v _

/-- An orthogonal vector and an orthogonal basis of its complement. -/
theorem paste {n : ℕ} (b : Basis (Fin (n+1)) K W) (u : Fin (n+1) → ℝ) (ξ : W →ₗ[K] K) (y : W)
    (hy : ξ y = 1) (h : ∀ i, ‖ξ (b i)‖*wnorm b u y ≤ Real.exp (u i))
    (x : Basis (Fin n) K (LinearMap.ker ξ)) (w : Fin n → ℝ)
    (hx : ∀ v : LinearMap.ker ξ, wnorm b u v = wnorm x w v) (e : Basis (Fin (n+1)) K W)
    (he : (e : Fin (n+1) → W) = Fin.cons y ((↑) ∘ x)) :
    wnorm b u = wnorm e (Fin.cons (Real.log (wnorm b u y)) w) := by
  have y0 : y ≠ 0 := fun z => by rw [z, map_zero] at hy; exact zero_ne_one hy
  have t0 := wnorm_pos b u y0
  have dual (v : W) : ‖ξ v‖*wnorm b u y ≤ wnorm b u v := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, ← le_div_iff₀ t0]
    refine norm_sum_le_of _ _ (div_nonneg (wnorm_nonneg _ _ _) t0.le) fun i _ => ?_
    rw [le_div_iff₀ t0, map_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)).trans (coord_le b u v i)
  refine wnorm_eq_of e _ fun c => ?_
  have sum : ∑ i, c i • e i = c 0 • y+((∑ i : Fin n, c i.succ • x i : LinearMap.ker ξ) : W) := by
    rw [Fin.sum_univ_succ, he]
    simp
  set z : LinearMap.ker ξ := ∑ i : Fin n, c i.succ • x i with hz
  have val : ξ (c 0 • y+(z : W)) = c 0 := by
    rw [map_add, map_smul, hy, smul_eq_mul, mul_one, show ξ z = 0 from z.property, add_zero]
  have nz : wnorm b u z = ⨆ i : Fin n, ‖c i.succ‖*Real.exp (w i) := by
    rw [hx, hz, wnorm_comb]
  have first : ‖c 0‖*wnorm b u y ≤ wnorm b u (c 0 • y+(z : W)) := by
    have := dual (c 0 • y+(z : W)); rwa [val] at this
  have second : wnorm b u z ≤ wnorm b u (c 0 • y+(z : W)) := by
    have := wnorm_add_le b u (c 0 • y+(z : W)) (-(c 0 • y))
    rw [add_neg_cancel_comm, wnorm_neg, wnorm_smul] at this
    exact this.trans (max_le le_rfl first)
  have bdd := (Set.finite_range fun i : Fin (n+1) =>
    ‖c i‖*Real.exp ((Fin.cons (Real.log (wnorm b u y)) w : Fin (n+1) → ℝ) i)).bddAbove
  rw [sum]
  refine le_antisymm ((wnorm_add_le b u _ _).trans (max_le ?_ ?_)) (Real.iSup_le (fun i => ?_)
    (wnorm_nonneg _ _ _))
  · rw [wnorm_smul]
    have := le_ciSup bdd 0
    simpa only [Fin.cons_zero, Real.exp_log t0] using this
  · rw [nz]
    refine Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun i => by positivity)
    have := le_ciSup bdd i.succ
    simpa only [Fin.cons_succ] using this
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero, Real.exp_log t0] using first
    · rw [Fin.cons_succ]
      refine le_trans ?_ second
      rw [nz]
      exact le_ciSup (f := fun i : Fin n => ‖c i.succ‖*Real.exp (w i)) (Set.finite_range _).bddAbove i

/-- Two split norms are split by one basis. -/
theorem common : ∀ {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W] (b b' : Basis (Fin n) K W)
    (u u' : Fin n → ℝ), ∃ (e : Basis (Fin n) K W) (w w' : Fin n → ℝ),
      wnorm b u = wnorm e w ∧ wnorm b' u' = wnorm e w'
  | 0, W, _, _, b, b', u, u' => ⟨b, u, u', rfl, by
      funext v; unfold wnorm; simp only [Real.iSup_of_isEmpty]⟩
  | n+1, W, _, _, b, b', u, u' => by
    obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin (n+1)))
      (fun i => wnorm b u (b' i)*Real.exp (-u' i)) ⟨0, mem_univ _⟩
    let y := b' i
    have y0 : y ≠ 0 := b'.ne_zero i
    obtain ⟨j, hj⟩ := exists_coord b u y
    have t0 : 0 < wnorm b u y := wnorm_pos b u y0
    have a0 : b.repr y j ≠ 0 := by
      intro z
      rw [z, norm_zero, zero_mul] at hj
      exact t0.ne' hj
    let ξ : W →ₗ[K] K := (b.repr y j)⁻¹ • b.coord j
    have ξa (v : W) : ξ v = (b.repr y j)⁻¹*b.repr v j := rfl
    have hy : ξ y = 1 := by rw [ξa, inv_mul_cancel₀ a0]
    have hbj : ‖ξ (b j)‖*wnorm b u y = Real.exp (u j) := by
      rw [ξa, Basis.repr_self, Finsupp.single_eq_same, mul_one, norm_inv, hj,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr a0)]
    have hb (k) : ‖ξ (b k)‖*wnorm b u y ≤ Real.exp (u k) := by
      by_cases h : k = j
      · rw [h]; exact hbj.le
      · rw [ξa, Basis.repr_self, Finsupp.single_eq_of_ne' h, mul_zero, norm_zero, zero_mul]
        exact (Real.exp_pos _).le
    have dual (v : W) : ‖ξ v‖*wnorm b u y ≤ wnorm b u v := by
      have n0 := norm_ne_zero_iff.mpr a0
      rw [ξa, norm_mul, norm_inv, hj]
      refine le_trans (le_of_eq ?_) (coord_le b u v j)
      field_simp
    have Ny : wnorm b' u' y = Real.exp (u' i) := wnorm_basis b' u' i
    have hb' (k) : ‖ξ (b' k)‖*wnorm b' u' y ≤ Real.exp (u' k) := by
      have h₁ := dual (b' k)
      have h₂ := hi k (mem_univ _)
      rw [Ny]
      have h₃ : ‖ξ (b' k)‖*wnorm b u y*Real.exp (-u' k) ≤ wnorm b u y*Real.exp (-u' i) :=
        (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans h₂
      rw [mul_comm ‖_‖, mul_assoc] at h₃
      have h₄ := le_of_mul_le_mul_left h₃ t0
      rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at h₄
      exact h₄
    have hbi : ‖ξ (b' i)‖*wnorm b' u' y = Real.exp (u' i) := by
      rw [show ξ (b' i) = 1 from hy, norm_one, one_mul, Ny]
    obtain ⟨x, hx⟩ := cut b u ξ j t0 hb hbj
    obtain ⟨x', hx'⟩ := cut b' u' ξ i (by rw [Ny]; exact Real.exp_pos _) hb' hbi
    obtain ⟨e, w, w', h₁, h₂⟩ := common x x' (u ∘ j.succAbove) (u' ∘ i.succAbove)
    have li : ∀ (c : K), ∀ x ∈ LinearMap.ker ξ, c • y+x = 0 → c = 0 := fun c x hx h => by
      have := congrArg ξ h
      rwa [map_add, map_smul, hy, show ξ x = 0 from hx, add_zero, map_zero, smul_eq_mul, mul_one] at this
    have sp : ∀ z : W, ∃ c : K, z+c • y ∈ LinearMap.ker ξ := fun z => ⟨-ξ z, by
      rw [LinearMap.mem_ker, map_add, map_smul, hy, smul_eq_mul, mul_one, add_neg_cancel]⟩
    let E := Basis.mkFinCons y e li sp
    have hE : (E : Fin (n+1) → W) = Fin.cons y ((↑) ∘ e) := Basis.coe_mkFinCons y e li sp
    exact ⟨E, _, _, paste b u ξ y hy hb e w (fun v => (hx v).trans (congrFun h₁ v)) E hE,
      paste b' u' ξ y hy hb' e w' (fun v => (hx' v).trans (congrFun h₂ v)) E hE⟩
end Common
end HarmonicMaps
