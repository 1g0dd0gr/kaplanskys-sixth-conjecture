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

public import LeanK6.SphereIntegrality.HarmonicMaps.Weights
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The relative position of two split norms

`minor j` is the largest `j`-minor of the change of basis between frames of
two norms, weighted by the norms. It depends only on the norms
(`minor_congr`), and in a common frame it is the sum of the `j` largest
differences of the weights. Norms in a bounded family are split by finitely
many bases (`finite_frames`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

/-- The coordinate matrix of the chosen vectors. -/
def slice {j : ℕ} (b : Basis (Fin n) K W) (y : Fin j → W) (f : Fin j → Fin n) : Matrix (Fin j) (Fin j) K :=
  fun a c => b.repr (y c) (f a)

/-- The weighted size of one minor. -/
def cell {j : ℕ} (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ) (q : (Fin j → Fin n) × (Fin j → Fin n)) : ℝ :=
  ‖(slice b (b' ∘ q.2) q.1).det‖*Real.exp (∑ a, u (q.1 a)-∑ a, u' (q.2 a))

/-- The largest weighted minor. -/
def minor (j : ℕ) (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ) : ℝ :=
  ⨆ q : (Fin j → Fin n) × (Fin j → Fin n), cell b b' u u' q

theorem cell_nonneg {j : ℕ} (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ)
    (q : (Fin j → Fin n) × (Fin j → Fin n)) : 0 ≤ cell b b' u u' q := by
  unfold cell; positivity

theorem cell_le {j : ℕ} (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ)
    (q : (Fin j → Fin n) × (Fin j → Fin n)) : cell b b' u u' q ≤ minor j b b' u u' :=
  le_ciSup (Set.finite_range _).bddAbove q

theorem minor_nonneg (j : ℕ) (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ) : 0 ≤ minor j b b' u u' :=
  Real.iSup_nonneg fun q => cell_nonneg b b' u u' q

/-- The first norm is replaced by a larger one. -/
theorem minor_left {j : ℕ} {b e b' : Basis (Fin n) K W} {u w u' : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h' : ∀ v, wnorm b u v ≤ C*wnorm e w v) : minor j b b' u u' ≤ C^j*minor j e b' w u' := by
  refine Real.iSup_le (fun q => ?_) (mul_nonneg (pow_nonneg hC j) (minor_nonneg _ _ _ _ _))
  obtain ⟨f, g⟩ := q
  -- the rows are combinations of the rows for the other basis
  have rows : slice b (b' ∘ g) f = fun a => ∑ i, b.repr (e i) (f a) •
      fun c => e.repr (b' (g c)) i := by
    funext a c
    have := congrArg (fun v => b.repr v (f a)) (e.sum_repr (b' (g c)))
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at this
    change b.repr (b' (g c)) (f a) = _
    rw [← this, Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have ex : (slice b (b' ∘ g) f).det = ∑ h : Fin j → Fin n,
      (∏ a, b.repr (e (h a)) (f a))*(slice e (b' ∘ g) h).det := by
    rw [rows]
    have := (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_sum
      (g := fun a i => b.repr (e i) (f a) • fun c => e.repr (b' (g c)) i)
    refine this.trans (sum_congr rfl fun h _ => ?_)
    exact (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_smul_univ _ _
  change ‖(slice b (b' ∘ g) f).det‖*_ ≤ _
  rw [← le_div_iff₀ (Real.exp_pos _), ex]
  refine norm_sum_le_of _ _ (div_nonneg (mul_nonneg (pow_nonneg hC j) (minor_nonneg _ _ _ _ _))
    (Real.exp_pos _).le) fun h _ => ?_
  rw [le_div_iff₀ (Real.exp_pos _), norm_mul, norm_prod]
  have each (a : Fin j) : ‖b.repr (e (h a)) (f a)‖*Real.exp (u (f a)) ≤ C*Real.exp (w (h a)) := by
    have := (coord_le b u (e (h a)) (f a)).trans (h' (e (h a)))
    rwa [wnorm_basis] at this
  calc (∏ a, ‖b.repr (e (h a)) (f a)‖)*‖(slice e (b' ∘ g) h).det‖*
        Real.exp (∑ a, u (f a)-∑ a, u' (g a))
      = (∏ a, ‖b.repr (e (h a)) (f a)‖*Real.exp (u (f a)))*
          (‖(slice e (b' ∘ g) h).det‖*Real.exp (-∑ a, u' (g a))) := by
        rw [prod_mul_distrib, ← Real.exp_sum, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (∏ a, C*Real.exp (w (h a)))*(‖(slice e (b' ∘ g) h).det‖*Real.exp (-∑ a, u' (g a))) :=
        mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by positivity) fun a _ => each a)
          (by positivity)
    _ = C^j*cell e b' w u' (h, g) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin, cell,
          sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cell_le e b' w u' (h, g)) (pow_nonneg hC j)

/-- The second norm is replaced by a smaller one. -/
theorem minor_right {j : ℕ} {b b' e' : Basis (Fin n) K W} {u u' w' : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h' : ∀ v, wnorm e' w' v ≤ C*wnorm b' u' v) : minor j b b' u u' ≤ C^j*minor j b e' u w' := by
  refine Real.iSup_le (fun q => ?_) (mul_nonneg (pow_nonneg hC j) (minor_nonneg _ _ _ _ _))
  obtain ⟨f, g⟩ := q
  have cols : (slice b (b' ∘ g) f).transpose = fun c => ∑ i, e'.repr (b' (g c)) i •
      fun a => b.repr (e' i) (f a) := by
    funext c a
    have := congrArg (fun v => b.repr v (f a)) (e'.sum_repr (b' (g c)))
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at this
    change b.repr (b' (g c)) (f a) = _
    rw [← this, Finset.sum_apply]
    exact sum_congr rfl fun i _ => rfl
  have ex : (slice b (b' ∘ g) f).det = ∑ h : Fin j → Fin n,
      (∏ c, e'.repr (b' (g c)) (h c))*(slice b (e' ∘ h) f).det := by
    rw [← Matrix.det_transpose, cols]
    have := (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_sum
      (g := fun c i => e'.repr (b' (g c)) i • fun a => b.repr (e' i) (f a))
    refine this.trans (sum_congr rfl fun h _ => ?_)
    rw [← Matrix.det_transpose (slice b (e' ∘ h) f)]
    exact (Matrix.detRowAlternating (n := Fin j) (R := K)).toMultilinearMap.map_smul_univ _ _
  change ‖(slice b (b' ∘ g) f).det‖*_ ≤ _
  rw [← le_div_iff₀ (Real.exp_pos _), ex]
  refine norm_sum_le_of _ _ (div_nonneg (mul_nonneg (pow_nonneg hC j) (minor_nonneg _ _ _ _ _))
    (Real.exp_pos _).le) fun h _ => ?_
  rw [le_div_iff₀ (Real.exp_pos _), norm_mul, norm_prod]
  have each (c : Fin j) : ‖e'.repr (b' (g c)) (h c)‖*Real.exp (-u' (g c)) ≤ C*Real.exp (-w' (h c)) := by
    have := (coord_le e' w' (b' (g c)) (h c)).trans (h' (b' (g c)))
    rw [wnorm_basis] at this
    rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀
      (Real.exp_pos _) (Real.exp_pos _)]
    exact this
  calc (∏ c, ‖e'.repr (b' (g c)) (h c)‖)*‖(slice b (e' ∘ h) f).det‖*
        Real.exp (∑ a, u (f a)-∑ a, u' (g a))
      = (∏ c, ‖e'.repr (b' (g c)) (h c)‖*Real.exp (-u' (g c)))*
          (‖(slice b (e' ∘ h) f).det‖*Real.exp (∑ a, u (f a))) := by
        rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (∏ c, C*Real.exp (-w' (h c)))*(‖(slice b (e' ∘ h) f).det‖*Real.exp (∑ a, u (f a))) :=
        mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => by positivity) fun a _ => each a)
          (by positivity)
    _ = C^j*cell b e' u w' (f, h) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin, cell,
          sum_neg_distrib, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cell_le b e' u w' (f, h)) (pow_nonneg hC j)

/-- The minors depend only on the norms. -/
theorem minor_congr {j : ℕ} {b e b' e' : Basis (Fin n) K W} {u w u' w' : Fin n → ℝ}
    (h : wnorm b u = wnorm e w) (h' : wnorm b' u' = wnorm e' w') : minor j b b' u u' = minor j e e' w w' := by
  have one {b e b' e' : Basis (Fin n) K W} {u w u' w' : Fin n → ℝ}
      (h : wnorm b u = wnorm e w) (h' : wnorm b' u' = wnorm e' w') :
      minor j b b' u u' ≤ minor j e e' w w' := by
    have h₁ := minor_left (j := j) (b' := b') (u' := u') zero_le_one
      (fun v => by rw [one_mul, h] : ∀ v, wnorm b u v ≤ 1*wnorm e w v)
    have h₂ := minor_right (j := j) (b := e) (u := w) zero_le_one
      (fun v => by rw [one_mul, h'] : ∀ v, wnorm e' w' v ≤ 1*wnorm b' u' v)
    rw [one_pow, one_mul] at h₁ h₂
    exact h₁.trans h₂
  exact le_antisymm (one h h') (one h.symm h'.symm)

section Diagonal
variable (e : Basis (Fin n) K W) (w w' : Fin n → ℝ)

theorem diag_ge (J : Finset (Fin n)) : Real.exp (∑ i ∈ J, (w i-w' i)) ≤ minor J.card e e w w' := by
  classical
  let f : Fin J.card → Fin n := fun a => (J.equivFin.symm a).val
  have inj : Function.Injective f := Subtype.val_injective.comp J.equivFin.symm.injective
  have one : slice e (e ∘ f) f = 1 := by
    funext a c
    change e.repr (e (f c)) (f a) = _
    rw [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp only [inj.eq_iff]
  have s (g : Fin n → ℝ) : ∑ a, g (f a) = ∑ i ∈ J, g i := by
    rw [← J.sum_coe_sort]
    exact (J.equivFin.symm.sum_comp fun x : J => g x)
  refine le_trans (le_of_eq ?_) (cell_le e e w w' (f, f))
  change _ = ‖(slice e (e ∘ f) f).det‖*Real.exp (∑ a, w (f a)-∑ a, w' (f a))
  rw [one, Matrix.det_one, norm_one, one_mul, s, s, sum_sub_distrib]

theorem diag_le {j : ℕ} {c : ℝ} (h : ∀ J : Finset (Fin n), J.card = j → ∑ i ∈ J, (w i-w' i) ≤ c) :
    minor j e e w w' ≤ Real.exp c := by
  classical
  refine Real.iSup_le (fun q => ?_) (Real.exp_pos _).le
  obtain ⟨f, g⟩ := q
  have en (a b) : slice e (e ∘ g) f a b = if g b = f a then 1 else 0 := by
    change e.repr (e (g b)) (f a) = _
    rw [Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  change ‖(slice e (e ∘ g) f).det‖*Real.exp (∑ a, w (f a)-∑ a, w' (g a)) ≤ _
  by_cases z : (slice e (e ∘ g) f).det = 0
  · rw [z, norm_zero, zero_mul]; exact (Real.exp_pos _).le
  have fi : Function.Injective f := by
    intro a b hab
    by_contra ne
    exact z (Matrix.det_zero_of_row_eq ne (by funext c; rw [en, en, hab]))
  have gi : Function.Injective g := by
    intro a b hab
    by_contra ne
    exact z (Matrix.det_zero_of_column_eq ne fun c => by rw [en, en, hab])
  have sub : univ.image f ⊆ univ.image g := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    by_contra no
    refine z (Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_)
    rw [en, ite_eq_right]
    exact fun h => no (mem_image.mpr ⟨b, mem_univ _, h⟩)
  have eq : univ.image f = univ.image g := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ fi, card_image_of_injective _ gi])
  have s₁ : ∑ a, w (f a) = ∑ i ∈ univ.image f, w i := (sum_image fun a _ b _ h => fi h).symm
  have s₂ : ∑ a, w' (g a) = ∑ i ∈ univ.image f, w' i := by
    rw [eq]; exact (sum_image fun a _ b _ h => gi h).symm
  have small : ‖(slice e (e ∘ g) f).det‖ ≤ 1 := by
    obtain ⟨π, hπ⟩ := det_le (slice e (e ∘ g) f)
    refine hπ.trans (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    rw [en]; split_ifs <;> simp
  rw [s₁, s₂, ← sum_sub_distrib]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le small).trans (Real.exp_le_exp.mpr (h _ ?_))
  rw [card_image_of_injective _ fi, card_univ, Fintype.card_fin]

/-- The differences of the weights are determined by the minors. -/
theorem diag_weight (i : Fin n) : ∃ j < n, w i-w' i =
    Real.log (minor (j+1) e e w w')-Real.log (minor j e e w w') := by
  classical
  let s : Fin n → ℝ := fun k => w k-w' k
  let I : Finset (Fin n) := univ.filter fun k => s i < s k
  have iI : i ∉ I := by simp [I]
  have bound (J : Finset (Fin n)) : ∑ k ∈ J, (s k-s i) ≤ ∑ k ∈ I, (s k-s i) := by
    calc ∑ k ∈ J, (s k-s i) ≤ ∑ k ∈ J, max (s k-s i) 0 := sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ ∑ k, max (s k-s i) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
      _ = ∑ k ∈ I, max (s k-s i) 0 := (sum_subset (subset_univ I) fun k _ hk => by
          refine max_eq_right (sub_nonpos.mpr (not_lt.mp fun h => hk ?_))
          exact mem_filter.mpr ⟨mem_univ _, h⟩).symm
      _ = _ := sum_congr rfl fun k hk => max_eq_left (sub_nonneg.mpr (mem_filter.mp hk).2.le)
  have shift (J : Finset (Fin n)) : ∑ k ∈ J, (s k-s i) = ∑ k ∈ J, s k-J.card*s i := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e₁ : minor I.card e e w w' = Real.exp (∑ k ∈ I, s k) := by
    refine le_antisymm (diag_le e w w' fun J hJ => ?_) (diag_ge e w w' I)
    have := bound J
    rw [shift, shift, hJ] at this
    exact (sub_le_sub_iff_right _).mp this
  have e₂ : minor (I.card+1) e e w w' = Real.exp (∑ k ∈ I, s k+s i) := by
    refine le_antisymm (diag_le e w w' fun J hJ => ?_) ?_
    · have := bound J
      rw [shift, shift, hJ] at this
      push_cast at this
      change ∑ k ∈ J, s k ≤ _
      linarith
    · have := diag_ge e w w' (insert i I)
      rwa [card_insert_of_notMem iI, sum_insert iI, add_comm (w i-w' i)] at this
  refine ⟨I.card, ?_, ?_⟩
  · have := card_lt_card (ssubset_univ_iff.mpr fun h => iI (h ▸ mem_univ i) : I ⊂ univ)
    rwa [card_univ, Fintype.card_fin] at this
  · rw [e₁, e₂, Real.log_exp, Real.log_exp, add_sub_cancel_left]
end Diagonal

theorem minor_pos {j : ℕ} (hj : j ≤ n) (b b' : Basis (Fin n) K W) (u u' : Fin n → ℝ) :
    0 < minor j b b' u u' := by
  obtain ⟨e, w, w', h, h'⟩ := common b b' u u'
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := j)
    (by rwa [card_univ, Fintype.card_fin])
  rw [minor_congr h h', ← hJ]
  exact (Real.exp_pos _).trans_le (diag_ge e w w' J)

section Finite

theorem wnorm_sum_lt {κ : Type*} (b : Basis (Fin n) K W) (u : Fin n → ℝ) (s : Finset κ) (f : κ → W)
    {c : ℝ} (hc : 0 < c) (h : ∀ k ∈ s, wnorm b u (f k) < c) : wnorm b u (∑ k ∈ s, f k) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty, wnorm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (wnorm_add_le b u _ _).trans_lt (max_lt (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

/-- A basis near an orthogonal basis is orthogonal. -/
theorem perturb (e e' : Basis (Fin n) K W) (w : Fin n → ℝ)
    (h : ∀ i, wnorm e w (e' i-e i) < Real.exp (w i)) : wnorm e w = wnorm e' w := by
  refine wnorm_eq_of e' w fun c => ?_
  by_cases hc : c = 0
  · subst hc
    simp [wnorm_zero]
  let v := ∑ i, c i • e i
  have nv : wnorm e w v = ⨆ i, ‖c i‖*Real.exp (w i) := wnorm_comb e w c
  have v0 : v ≠ 0 := by
    intro z
    have := congrArg (fun v => (e.repr v : Fin n → K)) z
    refine hc (funext fun i => ?_)
    have r := congrFun this i
    simp only [v] at r
    rwa [e.repr_sum_self, map_zero] at r
  have pos := wnorm_pos e w v0
  have split : ∑ i, c i • e' i = v+∑ i, c i • (e' i-e i) := by
    simp only [v, smul_sub, sum_sub_distrib]; abel
  rw [split, ← nv]
  refine wnorm_add_eq e w (wnorm_sum_lt e w _ _ pos fun i _ => ?_)
  rw [wnorm_smul]
  by_cases z : c i = 0
  · rw [z, norm_zero, zero_mul]; exact pos
  · refine (mul_lt_mul_of_pos_left (h i) (norm_pos_iff.mpr z)).trans_le ?_
    rw [nv]
    exact le_ciSup (f := fun i => ‖c i‖*Real.exp (w i)) (Set.finite_range _).bddAbove i

/-- A norm is bounded by the reference norm up to a factor in both directions. -/
def Near (b₀ : Basis (Fin n) K W) (R : ℝ) (N : W → ℝ) : Prop :=
  ∀ v, N v ≤ Real.exp R*wnorm b₀ 0 v ∧ wnorm b₀ 0 v ≤ Real.exp R*N v

/-- The vectors can be normalized, also when the norm of the field is trivial. -/
theorem exists_scale (b₀ : Basis (Fin n) K W) : ∃ q : ℝ, 0 < q ∧ ∀ v : W, v ≠ 0 →
    ∃ d : K, d ≠ 0 ∧ q ≤ ‖d‖*wnorm b₀ 0 v ∧ ‖d‖*wnorm b₀ 0 v ≤ 1 := by
  by_cases h : ∃ c : K, 1 < ‖c‖
  · obtain ⟨c, hc⟩ := h
    have c0 : 0 < ‖c‖ := zero_lt_one.trans hc
    refine ⟨‖c‖⁻¹, inv_pos.mpr c0, fun v hv => ?_⟩
    obtain ⟨m, h₁, h₂⟩ := exists_mem_Ico_zpow (wnorm_pos b₀ 0 hv) hc
    have q : 0 < ‖c‖^(m+1) := zpow_pos c0 _
    refine ⟨(c^(m+1))⁻¹, inv_ne_zero (zpow_ne_zero _ (norm_pos_iff.mp c0)), ?_, ?_⟩
    · rw [norm_inv, norm_zpow, inv_mul_eq_div, le_div_iff₀ q, zpow_add_one₀ c0.ne', mul_comm,
        mul_inv_cancel_right₀ c0.ne']
      exact h₁
    · rw [norm_inv, norm_zpow, inv_mul_eq_div]
      exact (div_le_one q).mpr h₂.le
  · push Not at h
    have one (c : K) (hc : c ≠ 0) : ‖c‖ = 1 := by
      refine le_antisymm (h c) ?_
      have := h c⁻¹
      rw [norm_inv] at this
      exact (inv_le_one₀ (norm_pos_iff.mpr hc)).mp this
    refine ⟨1, one_pos, fun v hv => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, b₀.repr v i ≠ 0 := by
        by_contra no
        push Not at no
        exact hv (b₀.repr.map_eq_zero_iff.mp (Finsupp.ext no))
      have := coord_le b₀ 0 v i
      rw [one _ hi, Pi.zero_apply, Real.exp_zero, mul_one] at this
      rwa [norm_one, one_mul]
    · rw [norm_one, one_mul]
      exact wnorm_le b₀ 0 zero_le_one fun i => by simpa using h _

/-- Finitely many bases suffice to split all pairs of norms in a bounded family. -/
theorem finite_frames [ProperSpace K] (b₀ : Basis (Fin n) K W) (R : ℝ) :
    ∃ (m : ℕ) (F : Fin m → Basis (Fin n) K W), ∀ (b b' : Basis (Fin n) K W)
      (u u' : Fin n → ℝ), Near b₀ R (wnorm b u) → Near b₀ R (wnorm b' u') →
        ∃ k w w', wnorm b u = wnorm (F k) w ∧ wnorm b' u' = wnorm (F k) w' := by
  obtain ⟨q, q0, hq⟩ := exists_scale b₀
  let M (e : Basis (Fin n) K W) : Fin n → Fin n → K := fun i j => b₀.repr (e i) j
  let G : Set (Fin n → Fin n → K) := {A | ∃ e : Basis (Fin n) K W, M e = A ∧
    ∀ i, q ≤ wnorm b₀ 0 (e i) ∧ wnorm b₀ 0 (e i) ≤ 1}
  let ε : ℝ := Real.exp (-R)*Real.exp (-R)*q
  have ε0 : 0 < ε := by positivity
  have tb : TotallyBounded G := by
    refine (isCompact_closedBall (0 : Fin n → Fin n → K) 1).totallyBounded.subset ?_
    rintro A ⟨e, rfl, he⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have := (coord_le b₀ 0 (e i) j).trans (he i).2
    simpa using this
  obtain ⟨t, tG, tf, cov⟩ := Metric.finite_approx_of_totallyBounded tb ε ε0
  choose F hF using fun k : t => tG k.property
  have := tf.to_subtype
  let κ := Finite.equivFin t
  refine ⟨Nat.card t, F ∘ κ.symm, fun b b' u u' h h' => ?_⟩
  obtain ⟨e₁, w₁, w₁', h₁, h₁'⟩ := common b b' u u'
  -- the common basis is normalized
  choose d d0 hd using fun i => hq _ (e₁.ne_zero i)
  let e : Basis (Fin n) K W := e₁.isUnitSMul fun i => (d0 i).isUnit
  have ea (i) : e i = d i • e₁ i := e₁.isUnitSMul_apply _ i
  have re (w : Fin n → ℝ) : wnorm e₁ w = wnorm e fun i => Real.log ‖d i‖+w i := by
    refine wnorm_eq_of e _ fun a => ?_
    simp only [ea, smul_smul]
    rw [wnorm_comb]
    congr 1; funext i
    rw [norm_mul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (d0 i)), mul_assoc]
  have mem : M e ∈ G := ⟨e, rfl, fun i => by rw [ea, wnorm_smul]; exact hd i⟩
  obtain ⟨k, kt, hk⟩ := Set.mem_iUnion₂.mp (cov mem)
  obtain ⟨eq, -⟩ := hF ⟨k, kt⟩
  have close (i : Fin n) : wnorm b₀ 0 (F ⟨k, kt⟩ i-e i) < ε := by
    rw [← neg_sub, wnorm_neg]
    refine lt_of_le_of_lt (wnorm_le b₀ 0 dist_nonneg fun j => ?_) (Metric.mem_ball.mp hk)
    rw [Pi.zero_apply, Real.exp_zero, mul_one, map_sub, sub_apply, ← dist_eq_norm]
    refine le_trans (le_of_eq ?_) ((dist_le_pi_dist (M e i) (k i) j).trans (dist_le_pi_dist (M e) k i))
    exact congrArg (dist (b₀.repr (e i) j)) (congrFun (congrFun eq i) j)
  have key {b : Basis (Fin n) K W} {u w : Fin n → ℝ} (h : Near b₀ R (wnorm b u)) (h₁ : wnorm b u = wnorm e w) :
      wnorm b u = wnorm (F ⟨k, kt⟩) w := by
    rw [h₁]
    refine perturb e _ w fun i => ?_
    rw [← wnorm_basis e w i, ← h₁]
    have low := (hd i).1
    rw [← wnorm_smul, ← ea] at low
    have a := (h (F ⟨k, kt⟩ i-e i)).1.trans_lt (mul_lt_mul_of_pos_left (close i) (Real.exp_pos R))
    have b₁ := low.trans (h (e i)).2
    refine a.trans_le ?_
    calc Real.exp R*ε = Real.exp (-R)*q := by
          simp only [ε]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-R)*(Real.exp R*wnorm b u (e i)) := mul_le_mul_of_nonneg_left b₁ (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine ⟨κ ⟨k, kt⟩, fun i => Real.log ‖d i‖+w₁ i, fun i => Real.log ‖d i‖+w₁' i, ?_, ?_⟩
  · rw [Function.comp_apply, κ.symm_apply_apply]; exact key h (h₁.trans (re _))
  · rw [Function.comp_apply, κ.symm_apply_apply]; exact key h' (h₁'.trans (re _))
end Finite
end HarmonicMaps
