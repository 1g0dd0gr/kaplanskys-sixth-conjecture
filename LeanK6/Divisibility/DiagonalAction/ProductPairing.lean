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
public import LeanK6.Divisibility.DiagonalAction.Multiplicity

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.EndComparison
open LeanK6.GroundField Module Matrix LeanK6.Power.Half
open LeanK6.TraceBounds LeanK6.TracePairing LeanK6.LocalBridge
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option maxRecDepth 4500

variable {K : Type} [Field K] {n : ℕ} {d m : Fin n → ℕ}

section Product

variable {V : Type} [Fintype V] [DecidableEq V] (A : Action (matrixTable d) K V)
local notation "S" => arrows A A
local notation "T" => TensorHomCoordinates.embed (arrows A A) (arrows A A)

def productEnd : Submodule K (Matrix (V × V) (V × V) K) where
  carrier := {f | ∀ i j, f * (A.mat i ⊗ₖ A.mat j) = (A.mat i ⊗ₖ A.mat j) * f}
  zero_mem' := fun _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero]
  add_mem' := by
    intro f g hf hg i j
    rw [Matrix.add_mul,Matrix.mul_add,hf,hg]
  smul_mem' := by
    intro c f hf i j
    rw [Matrix.smul_mul,Matrix.mul_smul,hf]

theorem productEnd_eq : productEnd A = LinearMap.range T := by
  ext f
  rw [TensorHomCoordinates.mem_range]
  exact TensorHomCoordinates.intertwines_iff f A.mat A.mat A.mat A.mat
    (fun j => ((matrixTable d).unitCoeff j : K)) (fun j => ((matrixTable d).unitCoeff j : K))
    A.unit A.unit A.unit A.unit

def external : S ⊗[K] S ≃ₗ[K] productEnd A :=
  (LinearEquiv.ofInjective T (TensorHomCoordinates.embed_injective _ _)).trans
    (LinearEquiv.ofEq _ _ (productEnd_eq A).symm)

theorem external_apply (f g : S) :
    (external A (f ⊗ₜ[K] g)).val = f.val ⊗ₖ g.val := TensorHomCoordinates.embed_pure _ _ _ _

variable [CharZero K]

def tensorPerfect : S ⊗[K] S ≃ₗ[K] Dual K (S ⊗[K] S) :=
  (TensorProduct.congr (arrows.tracePerfect A A) (arrows.tracePerfect A A)).trans
    (TensorProduct.dualDistribEquiv K S S)

theorem tensorPerfect_apply (z : S ⊗[K] S) (f g : S) :
    tensorPerfect A z (f ⊗ₜ[K] g) =
      Matrix.trace ((f.val ⊗ₖ g.val) * (external A z).val) := by
  induction z using TensorProduct.inductionOn with
  | add z w h k =>
    rw [map_add,LinearMap.add_apply,h,k,map_add,Submodule.coe_add,Matrix.mul_add,Matrix.trace_add]
  | tmul x y =>
    rw [external_apply,Matrix.trace_mul_comm,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
      tensorPerfect,LinearEquiv.trans_apply,TensorProduct.congr_tmul]
    rw [TensorProduct.dualDistribEquiv_tmul_tmul,arrows.tracePerfect_apply,
      arrows.tracePerfect_apply,mul_comm]

def tracePerfect : productEnd A ≃ₗ[K] Dual K (productEnd A) :=
  (external A).symm.trans ((tensorPerfect A).trans (external A).symm.dualMap)

theorem tracePerfect_apply (z w : productEnd A) :
    tracePerfect A z w = Matrix.trace (w.val * z.val) := by
  obtain ⟨x,rfl⟩ := (external A).surjective z
  obtain ⟨y,rfl⟩ := (external A).surjective w
  induction y using TensorProduct.inductionOn with
  | add z w h k =>
    rw [map_add,map_add,h,k,Submodule.coe_add,Matrix.add_mul,Matrix.trace_add]
  | tmul f g =>
    rw [tracePerfect,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply,LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply,
      tensorPerfect_apply,external_apply]

theorem ext_by_traces {x y : productEnd A}
    (h : ∀ f g : S, Matrix.trace ((f.val ⊗ₖ g.val) * x.val) =
      Matrix.trace ((f.val ⊗ₖ g.val) * y.val)) : x = y := by
  apply (tracePerfect A).injective
  have e : (tracePerfect A x).comp (external A).toLinearMap =
      (tracePerfect A y).comp (external A).toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      tracePerfect_apply,tracePerfect_apply,external_apply]
    exact h f g
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (external A).surjective z
  exact LinearMap.congr_fun e w

end Product

theorem commutes_iff
    (T : Matrix (Coord d m × Coord d m) (Coord d m × Coord d m) K) :
    CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m) T ↔
      T ∈ productEnd (actionOnBlocks K d m) := by
  refine ⟨?_,fun h => commutes_of_equivariant h⟩
  intro h
  rintro ⟨i,u,u'⟩ ⟨j,t,t'⟩
  have e := h i j u u' t t'
  rw [copy_inclusion,copy_inclusion] at e
  change T * (rho K m ⟨i,u,u'⟩ ⊗ₖ rho K m ⟨j,t,t'⟩) =
    (rho K m ⟨i,u,u'⟩ ⊗ₖ rho K m ⟨j,t,t'⟩) * T
  simp only [rho,Matrix.mul_kronecker_mul]
  exact e

end LeanK6.Divisibility.EndComparison
end
