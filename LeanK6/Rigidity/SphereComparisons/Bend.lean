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

public import LeanK6.Rigidity.SphereComparisons.CoordinateDual
public import LeanK6.Rigidity.SphereComparisons.Multiplicity
public import LeanK6.ColoredSpheres.RibbonOperators.Partner
public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4200

/-!
# The additional dual marking in the colored-link lemma

For a simple color X and a word Y, the map from an intertwiner f to (f ⊗ id) coev
identifies Hom(X,Y) with the invariants of Y ⊗ X*. The inverse first inserts an
invariant vector and then evaluates the final dual pair. We work in the bases used by
the ribbon action.
-/

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open scoped Matrix
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

section Linear
variable (k : Type*) [Field k] (m : ℕ)
variable (Y : Type*) [AddCommGroup Y] [Module k Y]
local notation "X" => Fin m → k
local notation "D" => LinearEquiv.symm (Basis.equivFun (Basis.dualBasis (Pi.basisFun k (Fin m))))

def tensorToLinearMap : Y ⊗[k] X ≃ₗ[k] (X →ₗ[k] Y) :=
  ((D).lTensor Y).trans ((TensorProduct.comm k Y (Dual k X)).trans (dualTensorHomEquiv k X Y))

theorem tensorToLinearMap_tmul (v : Y) (u x : X) :
    tensorToLinearMap k m Y (v ⊗ₜ[k] u) x = D u x • v := by
  simp only [tensorToLinearMap, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.comm_tmul, dualTensorHomEquiv_tmul]

theorem tensorToLinearMap_coev (f : X →ₗ[k] Y) :
    tensorToLinearMap k m Y (f.rTensor X (coev k m)) = f := by
  apply LinearMap.ext
  intro x
  simp only [coev, map_sum, LinearMap.rTensor_tmul, LinearMap.sum_apply, tensorToLinearMap_tmul,
    DualWordCoordinates.sameChosenDualBasis_equivFun_symm_eval, single_dotProduct, one_mul]
  simpa only [map_sum, map_smul] using congrArg f (col_expand x)

def markEval : X ⊗[k] X →ₗ[k] k :=
  (contractLeft k X).comp ((D).toLinearMap.rTensor X)

theorem markEval_tmul (u x : X) : markEval k m (u ⊗ₜ[k] x) = D u x := by
  rw [markEval, LinearMap.comp_apply, LinearMap.rTensor_tmul, contractLeft_apply]
  rfl

def closeLeg : (Y ⊗[k] X) ⊗[k] X →ₗ[k] Y :=
  (TensorProduct.rid k Y).toLinearMap.comp (((markEval k m).lTensor Y).comp
    (TensorProduct.assoc k Y X X).toLinearMap)

theorem tensorToLinearMap_eval (z : Y ⊗[k] X) (x : X) :
    tensorToLinearMap k m Y z x = closeLeg k m Y (z ⊗ₜ[k] x) := by
  induction z using TensorProduct.inductionOn with
  | tmul v u =>
    simp only [tensorToLinearMap_tmul, closeLeg, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      markEval_tmul, TensorProduct.rid_tmul]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hz, hw]
end Linear

section Action
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (i : Fin n)
variable {Y : Type*} [AddCommGroup Y] [Module k Y] (b : J →ₐ[k] Module.End k Y)

local notation "X" => Fin (d i) → k
local notation "D" => LinearEquiv.symm (Basis.equivFun (Basis.dualBasis (Pi.basisFun k (Fin (d i)))))

theorem markDual_read (g : J) (u x : X) :
    D (dualAct e i g u) x = D u (simple e i (antipode k g) x) := by
  exact DFunLike.congr_fun (sameChosenCoordinateDual_equiv e i g u) x

theorem markEval_equiv :
    Equivariant (pair (dualAct e i) (simple e i)) trivial (markEval k (d i)) := by
  intro g z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u x =>
    let r := ℛ k g
    have h := congrArg (acts (simple e i) x) (sum_antipode_mul_eq_smul r)
    simp only [map_sum, map_smul, map_mul, acts_apply, map_one,
      mul_apply_eq_comp, one_apply_eq_self] at h
    rw [pair_apply _ _ r, map_sum, trivial_apply, markEval_tmul]
    simp only [markEval_tmul, markDual_read]
    rw [← map_sum, h, map_smul, smul_eq_mul]

theorem closeLeg_equiv :
    Equivariant (pair (pair b (dualAct e i)) (simple e i)) b (closeLeg k (d i) Y) := by
  intro g z
  simp only [closeLeg, LinearMap.comp_apply]
  rw [reassoc b (dualAct e i) (simple e i) g z,
    lift_right _ _ b _ (markEval_equiv e i) g _, equiv_rid b g _]

theorem tensorToLinearMap_equiv (z : Y ⊗[k] X) (hz : z ∈ invSpace (pair b (dualAct e i))) :
    Equivariant (simple e i) b (tensorToLinearMap k (d i) Y z) := by
  intro g x
  rw [tensorToLinearMap_eval, tensorToLinearMap_eval,
    ← pair_fixed_left _ _ g hz x, closeLeg_equiv e i b g _]

def multiplicityToInvariantsInvariant :
    intertwinerSpace e i b ≃ₗ[k] invSpace (pair b (dualAct e i)) where
  toFun f := ⟨f.val.rTensor X (coev k (d i)), by
    intro g
    rw [← lift_left _ _ (dualAct e i) _ f.property g (coev k (d i)), coev_fixed e i g,
      map_smul]⟩
  invFun z := ⟨tensorToLinearMap k (d i) Y z.val, tensorToLinearMap_equiv e i b z.val z.property⟩
  left_inv f := Subtype.ext (tensorToLinearMap_coev k (d i) Y f.val)
  right_inv z := by
    apply Subtype.ext
    apply (tensorToLinearMap k (d i) Y).injective
    exact tensorToLinearMap_coev k (d i) Y _
  map_add' f g := by
    apply Subtype.ext
    change (f.val + g.val).rTensor X (coev k (d i)) =
      f.val.rTensor X (coev k (d i)) + g.val.rTensor X (coev k (d i))
    simp only [coev, map_sum, LinearMap.rTensor_tmul, LinearMap.add_apply,
      TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    change (c • f.val).rTensor X (coev k (d i)) = c • f.val.rTensor X (coev k (d i))
    simp only [coev, map_sum, LinearMap.rTensor_tmul, LinearMap.smul_apply,
      TensorProduct.smul_tmul', Finset.smul_sum]

end Action

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
