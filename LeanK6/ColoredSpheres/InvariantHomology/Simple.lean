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

public import LeanK6.ColoredSpheres.AlgebraObjects

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
open LeanK6.ColoredSpheres.Braid.Tails

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {A : Type*} [Ring A] [Algebra k A]
  {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W : Submodule k A}
  {T : Crossing k J}

/-- A single simple left ideal S of J and a single vector v ∈ S work in infinitely
many distinct degrees. In each degree d i we use s ↦ s · y i on S. Decompose 1
as a finite sum of vectors in simple left ideals to find a recurring summand. -/
theorem repeated_simple [IsSemisimpleRing J] (ρ : J →ₐ[k] Module.End k A)
    (hn : NoTail W ⊥) :
    ∃ (S : Submodule J J) (_ : IsSimpleModule J S) (v : S) (d : ℕ → ℕ) (y : ℕ → A),
      Function.Injective d ∧ (∀ i, y i ∈ W ^ d i) ∧ (∀ i, ρ (v : J) (y i) ≠ 0) := by
  classical
  have h1 : (1 : J) ∈ sSup {S : Submodule J J | IsSimpleModule J S} := by
    rw [IsSemisimpleModule.sSup_simples_eq_top]
    trivial
  obtain ⟨s, hs, hmem⟩ := Submodule.mem_sSup_iff_exists_finset.mp h1
  obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
    (fun I : Submodule J J => I) 1).mp hmem
  choose z hz he using fun i : ℕ =>
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => hn (i+1) h.le)
  have step (i : ℕ) : ∃ S : s, ρ ((v S.val : S.val) : J) (z i) ≠ 0 := by
    by_contra! h
    have eq : ρ (∑ S ∈ s, (v S : J)) (z i) = 0 := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun S hS => h ⟨S,hS⟩
    rw [hv,map_one,one_apply_eq_self] at eq
    exact he i eq
  choose pick hpick using step
  obtain ⟨S, hS⟩ := Finite.exists_infinite_fiber pick
  let d := Infinite.natEmbedding (pick ⁻¹' {S})
  refine ⟨S, hs S.property, v S, fun i => (d i).val + 1, fun i => z (d i),
    fun i j eq => d.injective (Subtype.ext (Nat.succ.inj eq)), fun i => hz _, ?_⟩
  intro i
  have h := hpick (d i)
  rw [show pick (d i) = S from (d i).property] at h
  exact h

section Dual
variable [Module.Finite k J] (S : Submodule J J)
local notation "X" => Dual k S
local notation "E" => dualTensorHomEquiv k S A

/-- The action on S* ⊗ A evaluated on a test vector of S. -/
theorem eval_action (ρ : J →ₐ[k] Module.End k A) (g : J) (w : X ⊗[k] A) (s : S) :
    E (pair (dualAction k J (Algebra.lsmul k k S)) ρ g w) s =
    ∑ i ∈ (ℛ k g).index, ρ ((ℛ k g).right i)
      (E w (antipode k ((ℛ k g).left i) • s)) := by
  induction w using TensorProduct.inductionOn with
  | tmul f b =>
    rw [pair_apply _ _ (ℛ k g)]
    simp only [map_sum,LinearMap.sum_apply,dualTensorHomEquiv_tmul,map_smul]
    rfl
  | add a b ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb,Finset.sum_add_distrib]

/-- Right multiplication affects only the B component of S* ⊗ B. -/
theorem eval_right (b : A) (w : X ⊗[k] A) (s : S) :
    E ((LinearMap.mulRight k b).lTensor X w) s = E w s * b := by
  induction w using TensorProduct.inductionOn with
  | tmul f a =>
    rw [LinearMap.lTensor_tmul,dualTensorHomEquiv_tmul,dualTensorHomEquiv_tmul,
      LinearMap.mulRight_apply,smul_mul_assoc]
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_mul]

variable {n : ℕ} (ρ : J →ₐ[k] Module.End k A) (y : Fin n → A)

/-- The right-module extension B^n → S* ⊗ B under S* ⊗ B ≃ Hom(S,B). -/
def extend : (Fin n → A) →ₗ[k] X ⊗[k] A :=
  (E).symm.toLinearMap.comp
    ({ toFun := fun c => ∑ i, (LinearMap.mulRight k (c i)).comp
        ((ρ.toLinearMap.flip (y i)).comp (S.subtype.restrictScalars k))
       map_add' := by
         intro c d
         ext a
         simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.comp_apply,
           LinearMap.mulRight_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
       map_smul' := by
         intro r c
         ext a
         simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
           LinearMap.mulRight_apply,Pi.smul_apply,mul_smul_comm,Finset.smul_sum,RingHom.id_apply] } : (Fin n → A) →ₗ[k] S →ₗ[k] A)

theorem extend_eval (c : Fin n → A) (s : S) :
    E (extend S ρ y c) s = ∑ i, ρ (s : J) (y i) * c i := by
  simp only [extend,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  change (∑ i, (LinearMap.mulRight k (c i)).comp
    ((ρ.toLinearMap.flip (y i)).comp (S.subtype.restrictScalars k))) s = _
  rw [LinearMap.sum_apply]
  rfl

theorem extend_right (c : Fin n → A) (b : A) :
    extend S ρ y (fun i => c i * b) = (LinearMap.mulRight k b).lTensor X (extend S ρ y c) := by
  apply (E).injective
  ext s
  rw [eval_right,extend_eval,extend_eval,Finset.sum_mul]
  simp only [mul_assoc]

theorem extend_equivariant (hm : MultActionCompat ρ)
    (hs : Function.Involutive (antipode k (A:=J))) (g : J) (c : Fin n → A) :
    extend S ρ y (fun i => ρ g (c i)) =
      pair (dualAction k J (Algebra.lsmul k k S)) ρ g (extend S ρ y c) := by
  apply (E).injective
  ext s
  rw [eval_action,extend_eval]
  simp only [extend_eval,mul_act hm hs (ℛ k g),map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_apply_eq_comp,← map_mul]
  rfl

/-- The shifted right kernel is the space of relations. By simplicity,
every vector of S is a translate of v. -/
theorem extend_kernel [IsSimpleModule J S] (v : S) (hv : v ≠ 0) :
    LinearMap.ker (extend S ρ y) = relations ρ (fun i => ρ (v : J) (y i)) Finset.univ := by
  ext c
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨by simp, fun g => ?_⟩
    have he := extend_eval S ρ y c (g • v)
    rw [h,map_zero,LinearMap.zero_apply] at he
    simp only [← mul_apply_eq_comp,← map_mul]
    exact he.symm
  · intro h
    apply (E).injective
    ext s
    obtain ⟨g,rfl⟩ := IsSimpleModule.toSpanSingleton_surjective J hv s
    rw [extend_eval,map_zero,LinearMap.zero_apply]
    have he := h.2 g
    simp only [← mul_apply_eq_comp,← map_mul] at he
    exact he

/-- The free-module lemma applied to X = S* gives a relation among the maps. -/
theorem simple_relation [CharZero k] [IsSimpleModule J S] [Nontrivial A]
    (v : S) (hv : v ≠ 0) (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J)))
    (hn : finrank k X < n) :
    relations ρ (fun i => ρ (v : J) (y i)) Finset.univ ≠ ⊥ := by
  rw [← extend_kernel S ρ y v hv]
  intro h
  have hi : Function.Injective (extend S ρ y) := by
    intro a b eq
    have hab : a - b ∈ LinearMap.ker (extend S ρ y) := by
      rw [LinearMap.mem_ker,map_sub,eq,sub_self]
    exact sub_eq_zero.mp (h.le hab)
  exact Nat.not_le_of_lt hn (LeanK6.Statements.lemma_3_1 ρ hu T hb
    (dualAction k J (Algebra.lsmul k k S)) (extend S ρ y) hi
    (extend_right S ρ y) (extend_equivariant S ρ y hm hs))

end Dual

/-- Choose dim X + 1 maps in distinct degrees and pass to a minimal
dependent subfamily. A singleton would annihilate a whole tail. -/
theorem minimal_pair [CharZero k] [IsSemisimpleRing J] [Module.Finite k J] [Nontrivial A]
    (G : Generated ρ δ W) (hn : NoTail W ⊥) (hp : SimpleTail ρ δ W)
    (hb : Channel.Braided ρ T) (hs : Function.Involutive (antipode k (A:=J))) :
    ∃ (n : ℕ) (x : Fin n → A) (d : Fin n → ℕ) (s : Finset (Fin n)),
      (∀ i, x i ∈ W ^ d i) ∧ Minimal ρ x s ∧ ∃ i ∈ s, ∃ j ∈ s, d j < d i := by
  obtain ⟨S,hS,v,d,y,hd,hy,hv⟩ := repeated_simple ρ hn
  have vne : v ≠ 0 := by
    intro h
    exact hv 0 (by rw [h,Submodule.coe_zero,map_zero,LinearMap.zero_apply])
  let n := finrank k (Dual k S) + 1
  let x (i : Fin n) := ρ (v : J) (y i.val)
  have hx (i : Fin n) : x i ∈ W ^ d i.val := G.pow _ _ _ (hy i.val)
  have h : relations ρ x Finset.univ ≠ ⊥ := simple_relation S ρ (fun i : Fin n => y i.val)
    v vne G.compat G.unit hb hs (Nat.lt_succ_self _)
  obtain ⟨s,H⟩ := minimal h
  exact ⟨n,x,(fun i => d i.val),s,hx,H,Tails.pair G hn hp hb hs
    (hd.comp Fin.val_injective) hx (fun i => hv i.val) H⟩

end Divisibility.InvariantHomology
