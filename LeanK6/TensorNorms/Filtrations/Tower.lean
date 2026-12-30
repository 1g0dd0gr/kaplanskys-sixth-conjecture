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

public import LeanK6.TensorNorms.Filtrations.Fiber

@[expose] public section

/-!
# A coherent chain of coevaluation comparisons (§6.2)

Fix L, R₀, q, identifications Rᵢ₊₁ ≃ Rᵢ ⊗ T for the one-site pullback T,
and ambient norms on the tensor words. The iterated maps to D₀ give
the quotient conditions along the chain. The right charts allow
reassociation and moving T past the exterior factors.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots.Tower
open LeanK6.Orthogonal Module Factors
open scoped TensorProduct
variable {K P B L : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] {q : Matrix B P K}
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {R : ℕ → Type} [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
    [∀ i, FiniteDimensional K (R i)]
    (E : ∀ i, R (i+1) ≃ₗ[K] R i ⊗[K] Fiber q K K)

def shift (L : Type) [AddCommGroup L] [Module K L] [FiniteDimensional K L] (i : ℕ) :
    L ⊗[K] R (i+1) ≃ₗ[K] Fiber q L (R i) :=
  (TensorProduct.congr (LinearEquiv.refl K L) (E i)).trans
    ((TensorProduct.assoc K L (R i) (Fiber q K K)).symm.trans
      (equivalence q (finBasis K L) (finBasis K (R i))))

omit [FiniteDimensional K L] in
theorem reassoc {M N S V : Type} [AddCommMonoid M] [Module K M] [AddCommMonoid N]
    [Module K N] [AddCommMonoid S] [Module K S] [AddCommMonoid V] [Module K V]
    (e : M ≃ₗ[K] N ⊗[K] S) (f : (L ⊗[K] N) ⊗[K] S ≃ₗ[K] V)
    (l : L) (r : N) (x : S) :
    ((TensorProduct.congr (LinearEquiv.refl K L) e).trans
      ((TensorProduct.assoc K L N S).symm.trans f)) (l ⊗ₜ[K] e.symm (r ⊗ₜ[K] x)) =
       f ((l ⊗ₜ[K] r) ⊗ₜ[K] x) := by
  rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply,LinearEquiv.refl_apply,
    LinearEquiv.trans_apply,TensorProduct.assoc_symm_tmul]

theorem shift_pure (i : ℕ) (l : L) (r : R i) (x : Fiber q K K) :
    drop q L (R i) (shift E L i (l ⊗ₜ[K] (E i).symm (r ⊗ₜ[K] x))) =
      ell q x • (l ⊗ₜ[K] r) := by
  refine (congrArg (drop q L (R i)) (reassoc (S := ↥(Fiber q K K)) (V := ↥(Fiber q L (R i)))
    (E i) (equivalence q (finBasis K L) (finBasis K (R i))) l r x)).trans ?_
  exact drop_place q (l ⊗ₜ[K] r) x

def π (L : Type) [AddCommGroup L] [Module K L] [FiniteDimensional K L] :
    ∀ i, (L ⊗[K] R i) →ₗ[K] (L ⊗[K] R 0)
  | 0 => LinearMap.id
  | i+1 => ((π L i).comp (drop q L (R i))).comp (shift E L i).toLinearMap

theorem π_pure (i : ℕ) (l : L) (r : R i) (x : Fiber q K K) :
    π E L (i+1) (l ⊗ₜ[K] (E i).symm (r ⊗ₜ[K] x)) =
      ell q x • π E L i (l ⊗ₜ[K] r) := by
  rw [π,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,shift_pure,map_smul]

variable (a₀ : L ⊗[K] R 0 → WithTop ℝ)
    (a : ∀ i, Total K L (R i) P → WithTop ℝ)

/-- The restriction at the next stage is independent of any choice of quotient norms. -/
def level : ∀ i, L ⊗[K] R i → WithTop ℝ
  | 0 => a₀
  | i+1 => (a i ∘ underlying q L (R i)) ∘ shift E L i

section Transport
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {u : U → WithTop ℝ} {r : V → WithTop ℝ}

theorem push_equiv {p : U →ₗ[K] V} (e : W ≃ₗ[K] U) :
    IsQuotient (p.comp e.toLinearMap) (u ∘ e) r ↔ IsQuotient p u r := by
  constructor
  · intro h y
    constructor
    · intro x hx
      obtain ⟨z,rfl⟩ := e.surjective x
      exact (h y).1 z hx
    · obtain ⟨z,hz,he⟩ := (h y).2
      exact ⟨e z,hz,he⟩
  · intro h y
    constructor
    · intro z hz
      exact (h y).1 (e z) hz
    · obtain ⟨x,hx,he⟩ := (h y).2
      obtain ⟨z,rfl⟩ := e.surjective x
      exact ⟨z,hx,he⟩

end Transport

theorem push_level (i : ℕ) (v : L ⊗[K] R 0 → WithTop ℝ) :
    IsQuotient (π E L (i+1)) (level E a₀ a (i+1)) v ↔
      IsQuotient ((π E L i).comp (drop q L (R i))) (a i ∘ underlying q L (R i)) v := by
  rw [π,level]
  exact push_equiv (K := K) (U := ↥(Fiber q L (R i))) (V := L ⊗[K] R 0)
    (W := L ⊗[K] R (i+1)) (u := a i ∘ underlying q L (R i)) (r := v)
    (p := (π E L i).comp (drop q L (R i))) (shift E L i)

variable {w : AddValuation K (WithTop ℝ)} [Nonempty B]
    {s : L ⊗[K] (P → K) → WithTop ℝ}
    {r : ∀ i, (P → K) ⊗[K] R i → WithTop ℝ}
    {n : ℕ}

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 650000 in
/-- At each stage Dᵢ carries the restriction norm. Injectivity of the inserted
coevaluation after the first quotient implies that each pair in the pullback is
determined by its second component. -/
theorem level_norm {g : Matrix P B K} (hg : q * g = 1)
    (ha₀ : IsNorm w a₀) (ha : ∀ i < n, IsNorm w (a i))
    (i : ℕ) (hi : i ≤ n) : IsNorm w (level E a₀ a i) := by
  cases i with
  | zero => exact ha₀
  | succ i =>
    have inj := Xi.right_injective (K := K) (V := L ⊗[K] (P → K))
      (W := (P → K) ⊗[K] R i) (Z := ↥(S q (R i)))
      (S q (R i)).subtype (Submodule.subtype_injective _)
    change Function.Injective (rightIn q L (R i)) at inj
    have h := insertImage_injective (leftOut q L (R i)) (ins K P L (R i))
      (Coev.matrix_conditions (L := L) (R := R i) hg).2 inj
    rw [level]
    have hv := IsNorm.pullback (V := Total K L (R i) P) (W := ↥(Fiber q L (R i)))
      (ha i hi) (underlying q L (R i)) h
    exact IsNorm.pullback (V := ↥(Fiber q L (R i))) (W := L ⊗[K] R (i+1))
      hv (shift E L i).toLinearMap (shift E L i).injective

/-- The word norms and adjacent identifications induce a sequence of norms down to a
common D₀. At every step the fibre maximum is attained. -/
theorem descend (balls : ScalarBalls w) (full : Function.Surjective w)
    {g : Matrix P B K} (hg : q * g = 1)
    (hs : IsNorm w s) (hr : ∀ i < n, IsNorm w (r i)) (ha₀ : IsNorm w a₀)
    (ha : ∀ i < n, IsNorm w (a i))
    (insert : ∀ i < n, Gain 0 (level E a₀ a i) (a i) (ins K P L (R i))) :
    ∃ down : ℕ → L ⊗[K] R 0 → WithTop ℝ, down 0 = a₀ ∧
      (∀ i ≤ n, IsNorm w (down i) ∧ IsQuotient (π E L i) (level E a₀ a i) (down i)) ∧
      (∀ i < n, IsQuotient ((π E L i).comp (drop q L (R i)))
        (a i ∘ underlying q L (R i)) (down (i+1))) := by
  have h₀ : IsQuotient (π E L 0) (level E a₀ a 0) a₀ := by
    rw [π,level]
    intro y
    refine ⟨?_,⟨y,rfl,rfl⟩⟩
    rintro x rfl
    exact le_rfl
  have existsAt (i : ℕ) (hi : i ≤ n) :
      ∃ v, IsNorm w v ∧ IsQuotient (π E L i) (level E a₀ a i) v := by
    induction i with
    | zero => exact ⟨a₀,ha₀,h₀⟩
    | succ i ih =>
      obtain ⟨v,_,hv⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨z,hz,hq,-⟩ := matrix_exchange balls full hg hs
        (hr i hi) (ha i hi) (level_norm E a₀ a hg ha₀ ha i (Nat.le_of_succ_le hi)) (insert i hi) (π E L i) hv
      exact ⟨z,hz,(push_level E a₀ a i z).mpr hq⟩
  have all (i : ℕ) :
      ∃ v, i ≤ n → IsNorm w v ∧ IsQuotient (π E L i) (level E a₀ a i) v := by
    by_cases hi : i ≤ n
    · obtain ⟨v,hv⟩ := existsAt i hi
      exact ⟨v,fun _ => hv⟩
    · exact ⟨a₀,fun h => (hi h).elim⟩
  choose down h using all
  refine ⟨down,(h 0 (Nat.zero_le _)).2.unique h₀,h,?_⟩
  intro i hi
  exact (push_level E a₀ a i _).mp (h (i+1) hi).2

end LeanK6.Flag.TensorSlots.Tower

end

/-!
# The residual Ξ branch as a tensor quotient

Form the sum of the images of the right summands before tensoring. On this subspace
the residual cell of the Ξ refinement has rank zero. The remaining branch is the
tensor quotient by the sum on the right, equipped with the two quotient norms.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots.Xi
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
attribute [local implicit_reducible] space
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K : Type} [Field K] {I : Type} [Fintype I]
    {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (j : ∀ i, U i →ₗ[K] W)

def join : (∀ i, U i) →ₗ[K] W := ∑ i, (j i).comp (LinearMap.proj i)

abbrev active := LinearMap.range (join j)

theorem belongs (i : I) (x : U i) : j i x ∈ active j := by
  classical
  refine ⟨Pi.single i x,?_⟩
  simp only [join,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k h
    rw [Pi.single_eq_of_ne h,map_zero]

/-- Intertwiners on the remaining positions descend to the entire residual branch. -/
theorem invariant (f : W →ₗ[K] W) (g : ∀ i, U i →ₗ[K] U i)
    (square : ∀ i x, f (j i x) = j i (g i x)) :
    ∀ x ∈ active j, f x ∈ active j := by
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => g i (x i),?_⟩
  simp only [join,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,map_sum,square]

variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K V] [FiniteDimensional K W]
    [∀ i, FiniteDimensional K (U i)]
    {s : V → WithTop ℝ} {r : W → WithTop ℝ} {a : V ⊗[K] W → WithTop ℝ}

/-- The remaining branches are a zero-dimensional cell and the quotient on the right. -/
theorem residual (balls : ScalarBalls w) (full : Function.Surjective w)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (inj : ∀ i, Function.Injective (j i))
    (e : I → W →ₗ[K] W)
    (gain : ∀ i x, a x ≤ a (TensorProduct.map LinearMap.id (e i) x))
    (gain' : ∀ i x, r x ≤ r (e i x))
    (fix : ∀ i x, e i (j i x) = j i x)
    (orth : ∀ i k, k ≠ i → ∀ x, e i (j k x) = 0)
    {r' : W ⧸ active j → WithTop ℝ} {a' : V ⊗[K] (W ⧸ active j) → WithTop ℝ}
    (hr' : IsNorm w r') (ha' : IsNorm w a')
    (hqr : IsQuotient (active j).mkQ r r') (hqa : IsQuotient (outR (active j) V) a a') :
    ∃ Z : Packet w, Z.rank = 0 ∧ Packet.Refines (space balls full hs hr ha)
      (Finset.univ.val.map (fun i => space balls full hs (hr.pullback (j i) (inj i))
        (ha.pullback _ (right_injective (j i) (inj i)))) +
        ({Z} + {space balls full hs hr' ha'})) := by
  let S := active j
  let c := cutR S balls full hs hr ha hr' ha' hqr hqa
  let B := space balls full hs (hr.restrict S) (restrictR S balls full hr ha)
  let A := fun i => space balls full hs (hr.pullback (j i) (inj i))
      (ha.pullback _ (right_injective (j i) (inj i)))
  let t (i : I) : U i →ₗ[K] S := (j i).codRestrict S (belongs j i)
  let u : ∀ i, (A i).V →ₗ[K] B.V := fun i => TensorProduct.map LinearMap.id (t i)
  have into (i : I) (x : (A i).V) : c.i (u i x) = TensorProduct.map LinearMap.id (j i) x := by
    change subR S V (TensorProduct.map LinearMap.id (t i) x) = _
    rw [subR,TensorProduct.map_map,LinearMap.id_comp]
    rfl
  let p := space balls full hs hr ha
  let d (i : I) : p.V →ₗ[K] p.V := TensorProduct.map LinearMap.id (e i)
  have lift (i : I) (x : (A i).V) : d i (c.i (u i x)) = c.i (u i x) := by
    have he : (e i).comp (j i) = j i := LinearMap.ext (fix i)
    rw [into]
    change TensorProduct.map LinearMap.id (e i) (TensorProduct.map LinearMap.id (j i) x) = _
    rw [TensorProduct.map_map,LinearMap.id_comp,he]
  have h : Separated Finset.univ B A u := by
    intro i _
    have ea (x : (A i).V) : p.act (c.i (u i x)) = (A i).act x := by rw [into]; rfl
    have er (x : (A i).V) : p.ref (c.i (u i x)) = (A i).ref x := by
      rw [into]
      exact right_ref balls full hr (j i) (inj i) x
    have ea' (x : B.V) : p.act (c.i x) = B.act x := congrFun c.sub x
    have er' (x : B.V) : p.ref (c.i x) = B.ref x := congrFun c.sub' x
    refine ⟨fun x => (ea x).ge.trans_eq (ea' _),fun x => (er x).ge.trans_eq (er' _),
      p,(d i).comp c.i,?_,?_,?_,?_,?_⟩
    · exact fun x => (ea' x).symm.le.trans (gain i _)
    · exact fun x => (er' x).symm.le.trans
        (projective_map LinearMap.id (e i) (fun _ => le_rfl) (gain' i) _)
    · intro x
      rw [LinearMap.comp_apply,lift,ea]
    · intro x
      rw [LinearMap.comp_apply,lift,er]
    · intro k _ hki x
      have he : (e i).comp (j k) = 0 := LinearMap.ext (orth i k hki)
      rw [LinearMap.comp_apply,into]
      change TensorProduct.map LinearMap.id (e i) (TensorProduct.map LinearMap.id (j k) x) = 0
      rw [TensorProduct.map_map,he]
      simp
  obtain ⟨Z,hZ⟩ := refine balls full h
  have eq := (hZ.sum balls full).1
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_map,Multiset.map_singleton,
    Multiset.sum_singleton] at eq
  have bound : B.rank ≤ ∑ i, (A i).rank := by
    change (finrank K (V ⊗[K] S) : ℝ) ≤ ∑ i, (finrank K (V ⊗[K] U i) : ℝ)
    have hh := LinearMap.finrank_range_le (join j)
    rw [finrank_pi_fintype] at hh
    simp only [finrank_tensorProduct,← Finset.mul_sum, Nat.cast_mul,← Nat.cast_sum]
    exact_mod_cast Nat.mul_le_mul_left (finrank K V) hh
  change (∑ i, (A i).rank) + Z.rank = B.rank at eq
  refine ⟨Z,le_antisymm (by linarith only [eq,bound]) Z.rank_nonneg,?_⟩
  rw [← add_assoc]
  exact .split c hZ (.leaf _)

end LeanK6.Flag.TensorSlots.Xi

end
