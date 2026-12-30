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

public import Mathlib.RingTheory.Jacobson.Ring
public import LeanK6.ColoredSpheres.BarComplex.Enveloping
public import LeanK6.Rigidity.PeriodMaps.ChainComparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The R-linear Hochschild comparison and its finite cokernel

The internal slots are R in the source and B in the target. The ring R acts on the
coefficient. Central insertion induces the chain maps used in the local comparison.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar
attribute [local instance low] coeffCommutes tensModule
universe u v
variable (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

abbrev centralHH (n : ℕ) := homolog k R B (relD k R B) n

def cycIns (n : ℕ) : cyR k R B (relD k R B) n →ₗ[R] cyR k R B (differential k B) n :=
  ((tensR k R B (insertion k R B (n+1))).comp (cyR k R B (relD k R B) n).subtype).codRestrict _
    (fun x => (cycles k R B n x).property)

def centralMap (n : ℕ) : centralHH k R B n →ₗ[R] targetHH k R B n :=
  (bdR k R B (relD k R B) n).mapQ (bdR k R B (differential k B) n) (cycIns k R B n) (by
    intro x hx
    change x.val ∈ range (tens k B (relD k R B (n+1))) at hx
    obtain ⟨y,hy⟩ := hx
    change tens k B (insertion k R B (n+1)) x.val ∈
      range (tens k B (differential k B (n+1)))
    refine ⟨tens k B (insertion k R B (n+2)) y,?_⟩
    rw [← comp_apply,← tens_comp,insertion_chain,tens_comp,comp_apply,hy])

theorem underlying_map (n : ℕ) (x : centralHH k R B n) :
    centralMap k R B n x = hhMap k R B n x := rfl

theorem cokernel_finite [Algebra.FiniteType k R] [Module.Finite R B] (n : ℕ) :
    Module.Finite R ((targetHH k R B n) ⧸ range (centralMap k R B n)) := by
  haveI := targetHH_finite k R B n
  exact Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)


scoped instance tensTower {T A U : Type*} [Ring T] [AddCommGroup U] [Module k U] [Module R U]
    [Module Tᵐᵒᵖ U] [SMulCommClass k R U] [SMulCommClass R Tᵐᵒᵖ U] [IsScalarTower k R U]
    [AddCommGroup A] [Module k A] [Module T A] :
    IsScalarTower k R (Tens k T U A) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change algebraMap k R c • (bal k T U A).mkQ z = c • (bal k T U A).mkQ z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,smul_add,smul_add,ha,hb]
    | tmul u a =>
      change algebraMap k R c • pair T k u a = c • pair T k u a
      rw [← pair_smul,IsScalarTower.algebraMap_smul R c u]
      unfold pair
      rw [← smul_tmul',map_smul]

theorem uniform_annihilation [Algebra.FiniteType k R] [Module.Finite R B]
    (a : Ideal R) (hf : SurjAway a (centralMap k R B 3)) :
    ∃ h : ℕ, 0 < h ∧ ∀ r ∈ a ^ h, ∀ z : targetHH k R B 3,
      r • z ∈ range (centralMap k R B 3) := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  haveI := targetHH_finite k R B 3
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := targetHH k R B 3)
  obtain ⟨h,pos,hh⟩ := powerForFamily _ _ hf v
  refine ⟨h,pos,?_⟩
  intro r hr z
  have hz : z ∈ Submodule.span R (Set.range v) := by rw [hv];exact trivial
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact hh i r hr
  | zero => rw [smul_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm r];exact Submodule.smul_mem _ a hx

end LeanK6.ColoredSpheres.Bar

