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

public import LeanK6.Algebra.GroundField
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.ColoredSpheres.RibbonOperators.FinitenessOverInvariants
public import LeanK6.ColoredSpheres.RibbonOperators.ColumnBraid
public import LeanK6.ColoredSpheres.RibbonOperators.SplitInvariant
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace LeanK6.Statements
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {B : Type*} [Ring B] [Algebra k B] (ρ : J →ₐ[k] End k B)

omit [CharZero k] in
/-- Cancellation of S(h₁) h₂ in S(h₁) h₂ ⊗ h₃. -/
theorem left_cancel {h : J} (r : Repr k h (J × J)) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
      (antipode k (r.left i) * (ℛ k (r.right i)).left j) ⊗ₜ[k] (ℛ k (r.right i)).right j =
      (1:J) ⊗ₜ[k] h := by
  let M : J ⊗[k] (J ⊗[k] J) →ₗ[k] J ⊗[k] J :=
    (((LinearMap.mul' k J).comp ((antipode k).rTensor J)).rTensor J).comp
      (TensorProduct.assoc k J J J).symm.toLinearMap
  have he := congrArg M
    (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i)))
  simp only [M,map_sum,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul,LinearMap.mul'_apply] at he
  rw [← he]
  simp only [← TensorProduct.sum_tmul, sum_antipode_mul_eq_algebraMap_counit]
  simpa only [map_sum,LinearMap.rTensor_tmul, Algebra.linearMap_apply,map_one]
    using congrArg ((Algebra.linearMap k J).rTensor J) (sum_counit_tmul_eq r)

omit [CharZero k] in
/-- On an invariant of X ⊗ Y the action on Y is the action of the antipode on X. -/
theorem invariant_transfer {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (τ : J →ₐ[k] End k X) (σ : J →ₐ[k] End k Y) {u : X ⊗[k] Y} (hu : u ∈ invSpace (pair τ σ))
    (g : J) : (σ g).lTensor X u = (τ (antipode k g)).rTensor Y u := by
  let Φ : J ⊗[k] J →ₗ[k] X ⊗[k] Y :=
    (LinearMap.applyₗ u).comp (pairAction τ σ).toLinearMap
  have hΦ (a : J) (z : J ⊗[k] J) : Φ ((a ⊗ₜ[k] 1) * z) = (τ a).rTensor Y (Φ z) := by
    change pairAction τ σ ((a ⊗ₜ[k] 1) * z) u = _
    rw [map_mul]
    have h : pairAction τ σ (a ⊗ₜ[k] 1) = (τ a).rTensor Y := by
      apply TensorProduct.ext'
      intro x y
      rw [pairAction_tmul,map_one]; rfl
    rw [h]; rfl
  have inner (a b : J) : ∑ j ∈ (ℛ k b).index, Φ ((a * (ℛ k b).left j) ⊗ₜ[k] (ℛ k b).right j) =
      counit (R:=k) b • (τ a).rTensor Y u := by
    have h : Φ (comul b) = counit (R:=k) b • u := hu b
    rw [← map_smul,← h,← hΦ,← (ℛ k b).eq,Finset.mul_sum,map_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  have he := congrArg Φ (left_cancel (ℛ k g))
  simp only [map_sum,inner] at he
  have h1 : Φ ((1:J) ⊗ₜ[k] g) = (σ g).lTensor X u := by
    change pairAction τ σ ((1:J) ⊗ₜ[k] g) u = _
    congr 1
    apply TensorProduct.ext'
    intro x y
    rw [pairAction_tmul,map_one]; rfl
  rw [← h1,← he]
  let L : J →ₗ[k] X ⊗[k] Y := (LinearMap.applyₗ u).comp
    ((LinearMap.rTensorHom Y).comp (τ.toLinearMap.comp (antipode k)))
  have h2 : ∑ i ∈ (ℛ k g).index, counit (R:=k) ((ℛ k g).right i) • (ℛ k g).left i = g := by
    have h := congrArg (TensorProduct.rid k J) (sum_tmul_counit_eq (ℛ k g))
    simpa only [map_sum,TensorProduct.rid_tmul,one_smul] using h
  have h3 := congrArg L h2
  simp only [map_sum,map_smul] at h3
  exact h3

/-- **Lemma 3.2 (1).** For J semisimple, the Jacobson radical of a finite-dimensional
J-module algebra is J-stable. -/
theorem lemma_3_2_1 [IsAlgClosed k] [Module.Finite k J] [IsSemisimpleRing J] [Module.Finite k B]
    (hm : MultActionCompat ρ) (h : J) {x : B} (hx : x ∈ Ring.jacobson B) :
    ρ h x ∈ Ring.jacobson B :=
  jacobson_stable ρ hm antipode_involutive h hx

/-- **Lemma 3.1.** Let B ≠ 0 be a commutative algebra object and X a
finite-dimensional J-module with action τ. If there is a monomorphism
B^n → X ⊗ B of right B-modules in Ind(K), then n ≤ dim X. -/
theorem lemma_3_1 [Nontrivial B] (hu : Channel.UnitAction ρ)
    (T : Crossing k J) (hb : Channel.Braided ρ T)
    {X : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X] (τ : J →ₐ[k] End k X)
    {n : ℕ} (f : (Fin n → B) →ₗ[k] X ⊗[k] B) (hf : Function.Injective f)
    (hr : ∀ (c : Fin n → B) (b : B), f (fun i => c i * b) = (LinearMap.mulRight k b).lTensor X (f c))
    (hJ : ∀ (g : J) (c : Fin n → B), f (fun i => ρ g (c i)) = pair τ ρ g (f c)) :
    n ≤ finrank k X := by
  classical
  let b := Module.finBasis k X
  let u (i : Fin n) : X ⊗[k] B := f (Pi.single i 1)
  have hinv (i) : u i ∈ invSpace (pair τ ρ) := by
    intro g
    rw [← hJ,← map_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simpa using hu g
    · simp [Pi.single_eq_of_ne h]
  have hc (i) : Crossing.IsColumn τ ρ (u i) := by
    have col (a : B) : Crossing.right k X B (u i ⊗ₜ[k] a) = f (Pi.single i a) := by
      rw [Crossing.right_map]
      unfold u
      rw [← hr]
      congr 1
      funext j
      by_cases h : j = i
      · simp [h]
      · simp [Pi.single_eq_of_ne h]
    intro g a
    rw [col,col,← hJ]
    congr 1
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  have e : Crossing.extendVectors u = f := Crossing.extendVectors_unique f hr
  have hi : Function.Injective (Orbit.columns k (Crossing.vectors b u)) := by
    intro c d h
    rw [Crossing.columns_vectors,Crossing.columns_vectors,e] at h
    exact hf ((Crossing.coordinates b B).injective h)
  have h : Fintype.card (Fin n) ≤ Fintype.card (Fin (finrank k X)) := by
    apply Orbit.rank_of_quotients (T.pairBraid τ b)
    intro m
    obtain ⟨π,hπ,_⟩ := T.column_quotient τ b ρ u hinv hb hc hi m
    exact ⟨π,hπ⟩
  simpa using h

/-- The invariants of a J-module algebra. -/
def invariants (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ) : Subalgebra k B where
  carrier := invSpace ρ
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := hu
  mul_mem' := by
    intro x y hx hy g
    rw [hm]
    have h := congrArg (fun z => x * ρ z y) (sum_counit_smul (ℛ k g))
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.mul_sum,
      mul_smul_comm] at h
    simp only [hx _,smul_mul_assoc]
    rw [h,hy g,mul_smul_comm]
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (invSpace ρ).smul_mem c hu

omit [CharZero k] in
/-- R = B^J is contained in the center of a commutative algebra object. -/
theorem invariants_central {T : Crossing k J} (hb : Channel.Braided ρ T)
    {x : B} (hx : x ∈ invSpace ρ) (y : B) : x * y = y * x := by
  rw [hb]
  have h := congrArg (fun z => ρ z y * x) T.counit_l
  simp only [map_sum,map_smul,map_one,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_mul,smul_mul_assoc,one_apply_eq_self] at h
  simp only [hx _,mul_smul_comm]
  exact h

omit [CharZero k] in
theorem generated_of_grading
    (hm : MultActionCompat ρ) (hu : Channel.UnitAction ρ)
    (𝓑 : ℕ → Submodule k B) [GradedAlgebra 𝓑]
    (hs : ∀ (j : ℕ) (g : J), ∀ x ∈ 𝓑 j, ρ g x ∈ 𝓑 j)
    (hf : (𝓑 1).FG) (hg : Algebra.adjoin k (𝓑 1 : Set B) = ⊤) :
    ∃ δ : B →ₐ[k] B, (∀ j : ℕ, ∀ x ∈ 𝓑 j, δ x = (2 : k) ^ j • x) ∧
      Tails.Generated ρ δ (𝓑 1) := by
  classical
  let δ₀ : (DirectSum ℕ fun j => 𝓑 j) →ₐ[k] B :=
    DirectSum.toAlgebra k (fun j => 𝓑 j) (fun j => ((2:k) ^ j) • (𝓑 j).subtype)
      (by simp) (by
        intro i j x y
        simp only [LinearMap.smul_apply,Submodule.subtype_apply,smul_mul_smul_comm,← pow_add]
        rfl)
  let δ : B →ₐ[k] B := δ₀.comp (DirectSum.decomposeAlgEquiv 𝓑).toAlgHom
  have hδ (j : ℕ) (x : B) (hx : x ∈ 𝓑 j) : δ x = (2:k) ^ j • x := by
    change δ₀ (DirectSum.decompose 𝓑 x) = _
    rw [DirectSum.decompose_of_mem 𝓑 hx]
    exact DirectSum.toModule_lof (R := k) (M := fun j => 𝓑 j)
      (φ := fun j => ((2:k) ^ j) • (𝓑 j).subtype) j ⟨x,hx⟩
  have hG : Tails.Generated ρ δ (𝓑 1) := by
    refine ⟨hf,fun g x hx => hs 1 g x hx,fun x hx => by rw [hδ 1 x hx,pow_one],?_,?_,hm,hu⟩
    · rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin k (𝓑 1 : Set B) := by rw [hg]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Submodule.mem_iSup_of_mem 1 (by rwa [pow_one])
      | algebraMap r =>
        refine Submodule.mem_iSup_of_mem 0 ?_
        rw [pow_zero]; exact Submodule.algebraMap_mem r
      | add x y _ _ hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
      | mul x y _ _ hx hy =>
        have h := Submodule.mul_mem_mul (hx trivial) (hy trivial)
        rw [Submodule.iSup_mul] at h
        refine (iSup_le fun i => ?_ : _ ≤ (⨆ n : ℕ, (𝓑 1) ^ n)) h
        rw [Submodule.mul_iSup]
        refine iSup_le fun j => ?_
        rw [← pow_add]
        exact le_iSup (fun n : ℕ => (𝓑 1) ^ n) (i+j)
    · intro g x
      induction x using DirectSum.Decomposition.inductionOn 𝓑 with
      | zero => simp
      | homogeneous x => rw [hδ _ _ x.2,hδ _ _ (hs _ g _ x.2),map_smul]
      | add x y hx hy => simp only [map_add,hx,hy]
  exact ⟨δ,hδ,hG⟩

end LeanK6.Statements
end
