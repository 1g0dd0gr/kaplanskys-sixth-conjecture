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

public import LeanK6.SphereIntegrality.HarmonicMaps.Exact
public import Mathlib.GroupTheory.CosetCover

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Two local forms at a point

The differences of the weights of two norms are determined up to order
(`same_steps`). So the first derivatives of the weights in two local forms are
the same list up to order, up to the error of the coarser form (`refine_form`). -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set Module Finset DirectSum

section Steps
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

theorem top_attained (b : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) : ∃ J : Finset (Fin n), J.card = j ∧ ∑ i ∈ J, b i = top b j := by
  classical
  let s := Tuple.sort fun i => -b i
  refine ⟨(univ.filter fun i : Fin n => (i : ℕ) < j).map s.toEmbedding,?_,?_⟩
  · rw [card_map,Fin.card_filter_val_lt,min_eq_right hj]
  · rw [sum_map,sum_filter]; rfl

/-- The differences of the weights of two norms are determined up to order. -/
theorem same_steps {e b : Basis (Fin n) K W} {w w' u u' : Fin n → ℝ} (h : wnorm e w = wnorm b u)
    (h' : wnorm e w' = wnorm b u') : ∃ π : Equiv.Perm (Fin n), ∀ i, u i-u' i = w (π i)-w' (π i) := by
  have k : ∀ {e b : Basis (Fin n) K W} {w w' u u' : Fin n → ℝ} (_ : wnorm e w = wnorm b u) (_ : wnorm e w' = wnorm b u')
      (j : ℕ), j ≤ n → top (fun i => w i-w' i) j ≤ top (fun i => u i-u' i) j := by
    intro e b w w' u u' h h' j hj
    obtain ⟨J,cJ,hJ⟩ := top_attained (fun i => w i-w' i) hj
    have h₁ := diag_ge e w w' J
    rw [cJ,minor_congr h h'] at h₁
    have h₂ := diag_le b u u' (j := j) (c := top (fun i => u i-u' i) j) fun J' c' => by
      rw [← c']; exact top_ge _ J'
    rw [← hJ]
    exact Real.exp_le_exp.mp (h₁.trans h₂)
  have t : ∀ j, j ≤ n → top (fun i => w i-w' i) j = top (fun i => u i-u' i) j := fun j hj =>
    le_antisymm (k h h' j hj) (k h.symm h'.symm j hj)
  let s := Tuple.sort fun i => -(w i-w' i)
  let s' := Tuple.sort fun i => -(u i-u' i)
  refine ⟨s'.symm.trans s,fun i => ?_⟩
  obtain ⟨i,rfl⟩ := s'.surjective i
  have h₁ := top_step (fun i => w i-w' i) i
  have h₂ := top_step (fun i => u i-u' i) i
  rw [t _ (by omega),t _ (by omega),h₂] at h₁
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact h₁

/-- The sum of the squares of the deviations from the means of the blocks. -/
theorem mean_spread {ι : Type} [Fintype ι] {κ : ι → ℕ} (D : (Σ a, Fin (κ a)) → ℝ) {s : ι → ℝ} (hs : ∀ a, ∑ j, D ⟨a,j⟩ = s a) :
    ∑ i, (D i-(κ i.1 : ℝ)⁻¹*s i.1)^2 = ∑ i, D i^2-∑ a, (κ a : ℝ)⁻¹*s a^2 := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (Nat.zero_le (κ a)).eq_or_lt with z | p
  · have : IsEmpty (Fin (κ a)) := by rw [← z]; infer_instance
    have z' : (κ a : ℝ) = 0 := by rw [← z]; exact Nat.cast_zero
    rw [Fintype.sum_empty,Fintype.sum_empty,z',inv_zero,zero_mul,sub_zero]
  have p : (κ a : ℝ) ≠ 0 := (Nat.cast_pos.mpr p).ne'
  have e : ∀ j : Fin (κ a), (D ⟨a,j⟩-(κ a : ℝ)⁻¹*s a)^2 = D ⟨a,j⟩^2-2*((κ a : ℝ)⁻¹*s a)*D ⟨a,j⟩+((κ a : ℝ)⁻¹*s a)^2 := fun j => by ring
  simp only [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp; ring
end Steps

section Pair
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {V : ι → Submodule K W} {V' : ι' → Submodule K W}
  (hV : IsInternal V) (hV' : IsInternal V') {κ : ι → ℕ} {κ' : ι' → ℕ} (β : ∀ a, Basis (Fin (κ a)) K (V a))
  (β' : ∀ a, Basis (Fin (κ' a)) K (V' a))

/-- The differences of the weights for two direct sums which split both norms. -/
theorem pair_steps {x x' : Bld K W n} (h : Along hV κ x) (h' : Along hV κ x') (k : Along hV' κ' x) (k' : Along hV' κ' x') :
    ∃ (D : (Σ a, Fin (κ' a)) → ℝ) (π : (Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a)),
      (∀ a, ∑ j, D ⟨a,j⟩ = bvol β' x'.val a-bvol β' x.val a) ∧
      (∀ a, ∑ j, D (π.symm ⟨a,j⟩) = bvol β x'.val a-bvol β x.val a) ∧ ∑ i, D i^2 = dist x x'^2 := by
  obtain ⟨y,w,w',h,h'⟩ := along_common hV h h'
  obtain ⟨z,v,v',k,k'⟩ := along_common hV' k k'
  obtain ⟨b,-⟩ := x.2
  let s : (Σ a, Fin (κ a)) ≃ Fin n := (hV.collectedBasis y).indexEquiv b
  let s' : (Σ a, Fin (κ' a)) ≃ Fin n := (hV'.collectedBasis z).indexEquiv b
  have re {J : Type} [Fintype J] (B : Basis J K W) (s : J ≃ Fin n) (w : J → ℝ) : wnorm (B.reindex s) (w ∘ s.symm) = wnorm B w := by
    funext v
    simp only [wnorm,Basis.repr_reindex_apply,Function.comp_apply]
    exact s.symm.iSup_comp (g := fun i => ‖B.repr v i‖*Real.exp (w i))
  obtain ⟨π,hπ⟩ := same_steps (e := (hV.collectedBasis y).reindex s) (b := (hV'.collectedBasis z).reindex s')
    (w := w' ∘ s.symm) (w' := w ∘ s.symm) (u := v' ∘ s'.symm) (u' := v ∘ s'.symm)
    (by rw [re,re,← h',← k']) (by rw [re,re,← h,← k])
  have e : ∀ i, v' i-v i = w' (s.symm (π (s' i)))-w (s.symm (π (s' i))) := fun i => by
    have := hπ (s' i)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using this
  refine ⟨fun i => v' i-v i,(s'.trans π).trans s.symm,fun a => ?_,fun a => ?_,?_⟩
  · rw [k,k',vol_blocks,vol_blocks,sub_sub_sub_cancel_right,← sum_sub_distrib]
  · rw [h,h',vol_blocks,vol_blocks,sub_sub_sub_cancel_right,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    refine (e _).trans ?_
    simp
  · rw [dist_index _ k k']
end Pair

section Refine
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {V : ι → Submodule K W} {V' : ι' → Submodule K W}
  (hV : IsInternal V) (hV' : IsInternal V') {κ : ι → ℕ} {κ' : ι' → ℕ} (β : ∀ a, Basis (Fin (κ a)) K (V a))
  (β' : ∀ a, Basis (Fin (κ' a)) K (V' a)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first derivatives of the weights in two forms at a point agree up to order and up to the error of the first form. -/
theorem refine_form {u : E → Bld K W n} {y : E} {ε₀ : ℝ} (A : ∀ᶠ x in 𝓝 y, Along hV κ (u x))
    (A' : ∀ᶠ x in 𝓝 y, Along hV' κ' (u x))
    (F : ∀ᶠ x in 𝓝 y, dist (u y) (u x)^2 ≤ ∑ a, (κ a : ℝ)⁻¹*(bvol β (u y).val a-bvol β (u x).val a)^2+(ε₀*‖y-x‖)^2)
    (F' : ∀ ε > 0, ∀ᶠ x in 𝓝 y,
      dist (u y) (u x)^2 ≤ ∑ a, (κ' a : ℝ)⁻¹*(bvol β' (u y).val a-bvol β' (u x).val a)^2+(ε*‖y-x‖)^2)
    {p : ι → E →L[ℝ] ℝ} {p' : ι' → E →L[ℝ] ℝ} (dp : ∀ a, HasFDerivAt (fun x => bvol β (u x).val a) (p a) y)
    (dp' : ∀ a, HasFDerivAt (fun x => bvol β' (u x).val a) (p' a) y) :
    ∃ π : (Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a),
      (∀ a, ∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹•p' (π.symm ⟨a,j⟩).1 = p a) ∧
      ∀ h, ∑ i, ((κ' i.1 : ℝ)⁻¹*p' i.1 h-(κ (π i).1 : ℝ)⁻¹*p (π i).1 h)^2 ≤ (ε₀*‖h‖)^2 := by
  have line : ∀ h : E, (∃ π : (Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a), ∀ a, ∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹*p' (π.symm ⟨a,j⟩).1 h = p a h) ∧
      ∑ i : Σ a, Fin (κ' a), ((κ' i.1 : ℝ)⁻¹*p' i.1 h)^2 ≤ ∑ a, (κ a : ℝ)⁻¹*p a h^2+(ε₀*‖h‖)^2 := by
    intro h
    let l : Filter ℝ := 𝓝[>] 0
    have tl : Tendsto (fun t : ℝ => y+t•h) l (𝓝 y) := by
      have : Continuous fun t : ℝ => y+t•h := by fun_prop
      have := this.tendsto 0
      rw [zero_smul,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have tp : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    have q : ∀ {f : E → ℝ} {g : E →L[ℝ] ℝ}, HasFDerivAt f g y → Tendsto (fun t : ℝ => t⁻¹*(f (y+t•h)-f y)) l (𝓝 (g h)) := by
      intro f g d
      have li : HasDerivAt (fun t : ℝ => y+t•h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
      have d0 : HasFDerivAt f g (y+(0 : ℝ)•h) := by simpa using d
      have := (d0.comp_hasDerivAt 0 li).tendsto_slope_zero_right
      simpa using this
    have ch : ∀ᶠ t : ℝ in l, ∃ q : ((Σ a, Fin (κ' a)) → ℝ) × ((Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a)),
        (∀ a, ∑ j, q.1 ⟨a,j⟩ = bvol β' (u (y+t•h)).val a-bvol β' (u y).val a) ∧
        (∀ a, ∑ j, q.1 (q.2.symm ⟨a,j⟩) = bvol β (u (y+t•h)).val a-bvol β (u y).val a) ∧
          ∑ i, q.1 i^2 = dist (u y) (u (y+t•h))^2 := by
      filter_upwards [tl.eventually A,tl.eventually A'] with t h₁ h₂
      obtain ⟨D,π,r⟩ := pair_steps hV hV' β β' A.self_of_nhds h₁ A'.self_of_nhds h₂
      exact ⟨(D,π),r⟩
    obtain ⟨t₀,ht₀⟩ := ch.exists
    have : Nonempty (((Σ a, Fin (κ' a)) → ℝ) × ((Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a))) := ⟨ht₀.choose⟩
    obtain ⟨f,hf⟩ := ch.choice
    -- the limits of the differences
    have lim : ∀ i, Tendsto (fun t => t⁻¹*(f t).1 i) l (𝓝 ((κ' i.1 : ℝ)⁻¹*p' i.1 h)) := by
      intro i
      have a : Tendsto (fun t => t⁻¹*((f t).1 i-(κ' i.1 : ℝ)⁻¹*(bvol β' (u (y+t•h)).val i.1-bvol β' (u y).val i.1))) l (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
        have ε' : 0 < ε/(2*(‖h‖+1)) := by positivity
        filter_upwards [hf,tp,tl.eventually (F' _ ε')] with t ht t0 hF
        rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos t0,inv_mul_lt_iff₀ t0]
        have s := mean_spread (f t).1 ht.1
        rw [ht.2.2] at s
        have m := single_le_sum (f := fun i => ((f t).1 i-(κ' i.1 : ℝ)⁻¹*(bvol β' (u (y+t•h)).val i.1-bvol β' (u y).val i.1))^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have n : ‖y-(y+t•h)‖ = t*‖h‖ := by
          rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg t0.le]
        rw [n] at hF
        have c : ∀ a, (bvol β' (u y).val a-bvol β' (u (y+t•h)).val a)^2 = (bvol β' (u (y+t•h)).val a-bvol β' (u y).val a)^2 := fun a => by ring
        simp only [c] at hF
        have b : ((f t).1 i-(κ' i.1 : ℝ)⁻¹*(bvol β' (u (y+t•h)).val i.1-bvol β' (u y).val i.1))^2 ≤ (ε/(2*(‖h‖+1))*(t*‖h‖))^2 := by
          linarith
        refine (abs_le_of_sq_le_sq b (by positivity)).trans_lt ?_
        have : ‖h‖/(‖h‖+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc ε/(2*(‖h‖+1))*(t*‖h‖) = t*ε*(‖h‖/(‖h‖+1))/2 := by field_simp
          _ < t*ε := by nlinarith [mul_pos t0 ε0]
      have b := a.add ((q (dp' i.1)).const_mul (κ' i.1 : ℝ)⁻¹)
      rw [zero_add] at b
      refine b.congr fun t => ?_
      ring
    constructor
    · -- one order occurs for arbitrarily small `t`
      have : ∃ π, ∃ᶠ t in l, (f t).2 = π := by
        by_contra c
        push Not at c
        have : ∀ᶠ t in l, ∀ π, (f t).2 ≠ π := eventually_all.mpr c
        obtain ⟨t,ht⟩ := this.exists
        exact ht _ rfl
      obtain ⟨π,hπ⟩ := this
      refine ⟨π,fun a => ?_⟩
      have h₁ : Tendsto (fun t => ∑ j, t⁻¹*(f t).1 (π.symm ⟨a,j⟩)) l (𝓝 (∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹*p' (π.symm ⟨a,j⟩).1 h)) :=
        tendsto_finsetSum _ fun j _ => lim _
      have h₂ := q (dp a)
      have eq : ∃ᶠ t in l, ∑ j, t⁻¹*(f t).1 (π.symm ⟨a,j⟩) = t⁻¹*(bvol β (u (y+t•h)).val a-bvol β (u y).val a) :=
        (hπ.and_eventually hf).mono fun t ⟨e,ht⟩ => by rw [← mul_sum,← ht.2.1 a,e]
      exact tendsto_nhds_unique_of_frequently_eq h₁ h₂ eq
    · have h₁ : Tendsto (fun t => ∑ i, (t⁻¹*(f t).1 i)^2) l (𝓝 (∑ i : Σ a, Fin (κ' a), ((κ' i.1 : ℝ)⁻¹*p' i.1 h)^2)) :=
        tendsto_finsetSum _ fun i _ => (lim i).pow 2
      have h₂ : Tendsto (fun t => ∑ a, (κ a : ℝ)⁻¹*(t⁻¹*(bvol β (u (y+t•h)).val a-bvol β (u y).val a))^2+(ε₀*‖h‖)^2) l
          (𝓝 (∑ a, (κ a : ℝ)⁻¹*p a h^2+(ε₀*‖h‖)^2)) :=
        (tendsto_finsetSum _ fun a _ => ((q (dp a)).pow 2).const_mul _).add_const _
      refine le_of_tendsto_of_tendsto h₁ h₂ ?_
      filter_upwards [hf,tp,tl.eventually F] with t ht t0 hF
      have n : ‖y-(y+t•h)‖ = t*‖h‖ := by
        rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg t0.le]
      rw [n,← ht.2.2] at hF
      have e₁ : ∑ i, (t⁻¹*(f t).1 i)^2 = t⁻¹^2*∑ i, (f t).1 i^2 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have e₂ : ∑ a, (κ a : ℝ)⁻¹*(t⁻¹*(bvol β (u (y+t•h)).val a-bvol β (u y).val a))^2+(ε₀*‖h‖)^2 =
          t⁻¹^2*(∑ a, (κ a : ℝ)⁻¹*(bvol β (u y).val a-bvol β (u (y+t•h)).val a)^2+(ε₀*(t*‖h‖))^2) := by
        rw [mul_add,mul_sum]
        congr 1
        · exact sum_congr rfl fun _ _ => by ring
        · field_simp
      rw [e₁,e₂]
      exact mul_le_mul_of_nonneg_left hF (by positivity)
  -- one order for all directions
  let H (π : (Σ a, Fin (κ' a)) ≃ Σ a, Fin (κ a)) : Submodule ℝ E :=
    ⨅ a, LinearMap.ker (∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹•p' (π.symm ⟨a,j⟩).1-p a).toLinearMap
  have mem : ∀ π h, h ∈ H π ↔ ∀ a, ∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹*p' (π.symm ⟨a,j⟩).1 h = p a h := fun π h => by
    simp only [H,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
    refine forall_congr' fun a => ?_
    rw [_root_.sub_apply,sub_eq_zero,_root_.sum_apply]
    rfl
  obtain ⟨π,hπ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := H) (by
    refine eq_univ_of_forall fun h => ?_
    obtain ⟨π,hπ⟩ := (line h).1
    exact mem_iUnion.mpr ⟨π,(mem π h).mpr hπ⟩)
  have all : ∀ h a, ∑ j, (κ' (π.symm ⟨a,j⟩).1 : ℝ)⁻¹*p' (π.symm ⟨a,j⟩).1 h = p a h := fun h => (mem π h).mp (by rw [hπ]; trivial)
  refine ⟨π,fun a => ?_,fun h => ?_⟩
  · ext h; rw [← all h a,_root_.sum_apply]; rfl
  · have s := mean_spread (fun i => (κ' (π.symm i).1 : ℝ)⁻¹*p' (π.symm i).1 h) (all h)
    rw [← Equiv.sum_comp π] at s
    have r := Equiv.sum_comp π.symm fun i => ((κ' i.1 : ℝ)⁻¹*p' i.1 h)^2
    simp only [Equiv.symm_apply_apply] at s
    rw [s,r]
    linarith [(line h).2]
end Refine
end HarmonicMaps
