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
public import LeanK6.Divisibility.ProductCategories.RepUniversalMatrix
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

open LeanK6.Statements.Fusion
variable {k : Type} [Field k] [Linear k C] {S : Type} [Fintype S] (A : Simples k C S)
open LeanK6.Power.Half.Double
open scoped TensorProduct

def paired (i : S × S) : Pair k C := ⟨A.obj i.1, A.obj i.2⟩

theorem paired_nonzero (i : S × S) : 𝟙 (paired A i) ≠ 0 := by
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one k (A.nonzero i.1)
  let W := A.obj i.2 ⟶ A.obj i.2
  intro h
  change (𝟙 (A.obj i.1)) ⊗ₜ[k] (𝟙 (A.obj i.2)) = 0 at h
  have e := congrArg (TensorProduct.map u (LinearMap.id : W →ₗ[k] W)) h
  rw [TensorProduct.map_tmul, map_zero, hu, LinearMap.id_apply] at e
  have H := congrArg (TensorProduct.lid k W) e
  apply A.nonzero i.2
  simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using H

theorem paired_scalar (i : S × S) (f : paired A i ⟶ paired A i) :
    ∃ c : k, f = c • 𝟙 (paired A i) := by
  change (A.obj i.1 ⟶ A.obj i.1) ⊗[k] (A.obj i.2 ⟶ A.obj i.2) at f
  change ∃ c : k, f = c • ((𝟙 (A.obj i.1)) ⊗ₜ[k] (𝟙 (A.obj i.2)))
  induction f using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [hx, hy, add_smul]⟩
  | tmul a b =>
    obtain ⟨x, hx⟩ := A.scalar i.1 a
    obtain ⟨y, hy⟩ := A.scalar i.2 b
    exact ⟨x * y, by rw [hx, hy, TensorProduct.smul_tmul_smul]⟩

theorem paired_distinct (i j : S × S) (h : i ≠ j) (f : paired A i ⟶ paired A j) :
    f = 0 := by
  change (A.obj i.1 ⟶ A.obj j.1) ⊗[k] (A.obj i.2 ⟶ A.obj j.2) at f
  induction f using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul a b =>
    by_cases h' : i.1 = j.1
    · have h'' : i.2 ≠ j.2 := fun e => h (Prod.ext h' e)
      rw [A.distinct _ _ h'' b, TensorProduct.tmul_zero]
    · rw [A.distinct _ _ h' a, TensorProduct.zero_tmul]

def pairSimples : Simples k (Pair k C) (S × S) where
  obj := Fus.Labels.ofSimple (paired A)
  nonzero := paired_nonzero A
  scalar := paired_scalar A
  distinct := paired_distinct A
  split X := by
    obtain ⟨m, e, q, h⟩ := A.split X.left
    obtain ⟨n, d, r, g⟩ := A.split X.right
    let t (i : S × S) := (finProdFinEquiv (m := m i.1) (n := n i.2)).symm
    refine ⟨fun i => m i.1 * n i.2,
      fun i a => e i.1 (t i a).1 ⊗ₜ[k] d i.2 (t i a).2,
      fun i a => q i.1 (t i a).1 ⊗ₜ[k] r i.2 (t i a).2, ?_⟩
    calc
      _ = ∑ i, ∑ j, ∑ z : Fin (m i) × Fin (n j),
          (q i z.1 ≫ e i z.1) ⊗ₜ[k] (r j z.2 ≫ d j z.2) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Fintype.sum_equiv (t (i,j))
        intro a
        exact Pair.compose_pure (X := X) (Y := paired A (i,j)) (Z := X) _ _ _ _
      _ = 𝟙 X := by
        simp only [Fintype.sum_prod_type, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, h, g]
        rfl

local notation "U" => Mat_.embedding C

def matrixSimples : Simples k (Mat_ C) S where
  obj := Fus.Labels.ofSimple (fun i => (U).obj (A.obj i))
  nonzero i h := by
    apply A.nonzero i
    apply (U).map_injective
    rw [(U).map_id, Functor.map_zero]
    exact h
  scalar i f := by
    obtain ⟨f, rfl⟩ := (U).map_surjective (show (U).obj (A.obj i) ⟶ (U).obj (A.obj i) from f)
    obtain ⟨c, hc⟩ := A.scalar i f
    refine ⟨c, ?_⟩
    rw [hc, Functor.map_smul, (U).map_id]
    rfl
  distinct i j h f := by
    obtain ⟨f, rfl⟩ := (U).map_surjective (show (U).obj (A.obj i) ⟶ (U).obj (A.obj j) from f)
    rw [A.distinct i j h f, Functor.map_zero]
  split M := by
    choose m e q h using fun j => A.split (M.X j)
    let n (i : S) := ∑ j, m j i
    let t (i : S) : Fin (n i) ≃ Σ j, Fin (m j i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, n])).symm
    refine ⟨n, fun i a => (U).map (e (t i a).1 i (t i a).2) ≫ inclusion M (t i a).1,
      fun i a => projection M (t i a).1 ≫ (U).map (q (t i a).1 i (t i a).2), ?_⟩
    calc
      _ = ∑ i, ∑ j, ∑ a, projection M j ≫ (U).map (q j i a ≫ e j i a) ≫ inclusion M j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Fintype.sum_sigma (fun p : Σ j, Fin (m j i) =>
          projection M p.1 ≫ (U).map (q p.1 i p.2 ≫ e p.1 i p.2) ≫ inclusion M p.1)]
        apply Fintype.sum_equiv (t i)
        intro a
        rw [Functor.map_comp, Category.assoc, Category.assoc]
      _ = 𝟙 M := by
        rw [Finset.sum_comm, ← total M]
        apply Finset.sum_congr rfl
        intro j _
        simp only [← comp_sum, ← sum_comp, ← Functor.map_sum, h, (U).map_id, Category.id_comp]

def productSimples : Simples k (Mat_ (Pair k C)) (S × S) :=
  matrixSimples (pairSimples A)

end LeanK6.Divisibility.ProductCenter.Universal
end
