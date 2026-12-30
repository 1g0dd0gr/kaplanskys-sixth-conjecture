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

public import LeanK6.Rigidity.SphereComparisons.ExtendedSplit
public import LeanK6.Rigidity.SphereComparisons.WordChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds
open Module Coalgebra HopfAlgebra
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
variable {k K H ι : Type} [Field k] [Field K] [Ring H] [HopfAlgebra k H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
variable (σ : k →+* K) (a : Basis ι k H) (ha : Fits a t)

section Coalgebra
open scoped TensorProduct
open LeanK6.TraceBounds
variable [Algebra k K] {H' : Type} [Ring H'] [HopfAlgebra K H']
  {n : ℕ} {d : Fin n → ℕ}
  (a : Basis ι k H) (a' : Basis ι K H')
  (ha : Fits a t) (ha' : Fits a' t)
  (sa : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
  (sa' : Function.Involutive (HopfAlgebra.antipode K (A:=H')))
  (h : read a' = algebraMap k K ∘ read a)
  (e : Presented t (read a) ≃ₐ[k] SplitAlg k d)

local notation "J₀" => Presented t (read a)
local notation "J₁" => Presented t (read a')
local notation "F₁" => modelMap a a' h
local notation "F₂" => TensorProduct.map F₁ F₁
local notation "E₁" => modelSplit a a' h ha ha' e

theorem tensor_map_mul (u v : J₀ ⊗[k] J₀) :
    F₂ (u*v) = F₂ u * F₂ v := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul,map_add,map_add,hx,hy,add_mul]
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [mul_add,map_add,map_add,hv,hw,mul_add]
    | tmul v w => simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        modelMap_apply, map_mul]

theorem tensor_map_scalar (r : k) :
    F₂ (algebraMap k (J₀ ⊗[k] J₀) r) =
    algebraMap K (J₁ ⊗[K] J₁) (algebraMap k K r) := by
  have u : F₂ (1 : J₀ ⊗[k] J₀) = (1 : J₁ ⊗[K] J₁) := by
    change F₂ ((1:J₀) ⊗ₜ[k] (1:J₀)) = (1:J₁) ⊗ₜ[K] (1:J₁)
    simp only [TensorProduct.map_tmul,modelMap_apply,map_one]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    LinearMap.map_smulₛₗ, u]

theorem model_comul (z : J₀) :
    letI := DoubleOperations.hopf a ha sa (splitBasis e)
    letI := DoubleOperations.hopf a' ha' sa' (splitBasis E₁)
    F₂ (Coalgebra.comul (R:=k) z) = Coalgebra.comul (R:=K) (F₁ z) := by
  let C := DoubleOperations.delta a ha (splitBasis e)
  let C' := DoubleOperations.delta a' ha' (splitBasis E₁)
  change F₂ (C z) = C' (F₁ z)
  simp only [modelMap_apply]
  refine LeanK6.Power.Half.Double.induction (p:= fun z => F₂ (C z) = C' (modelRing a a' h z)) ?_ ?_ ?_ ?_ ?_ z
  · intro r
    rw [AlgHom.commutes, modelRing_scalar, AlgHom.commutes, tensor_map_scalar]
  · intro i
    rw [modelRing_genR]
    have q := (DoubleOperations.r_model a ha sa (splitBasis e)).delta i
    have q' := (DoubleOperations.r_model a' ha' sa' (splitBasis E₁)).delta i
    change C (genR t (read a) i) = _ at q
    change C' (genR t (read a') i) = _ at q'
    rw [q,q']
    simp only [baseLeg, map_sum, LinearMap.map_smulₛₗ, TensorProduct.map_tmul,
      modelMap_apply, modelRing_genR, h]
    rfl
  · intro i
    rw [modelRing_genA]
    have q := (DoubleOperations.a_model a ha sa (splitBasis e)).delta i
    have q' := (DoubleOperations.a_model a' ha' sa' (splitBasis E₁)).delta i
    change C (genA t (read a) i) = _ at q
    change C' (genA t (read a') i) = _ at q'
    rw [q,q']
    simp only [dualLeg, map_sum, LinearMap.map_smulₛₗ, TensorProduct.map_tmul,
      modelMap_apply, modelRing_genA, map_natCast]
  · intro x y hx hy
    rw [map_mul, tensor_map_mul, hx, hy, map_mul, map_mul]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]

theorem model_counit (z : J₀) :
    letI := DoubleOperations.hopf a ha sa (splitBasis e)
    letI := DoubleOperations.hopf a' ha' sa' (splitBasis E₁)
    Coalgebra.counit (R:=K) (F₁ z) = algebraMap k K (Coalgebra.counit (R:=k) z) := by
  let E := DoubleOperations.eps a ha
  let E' := DoubleOperations.eps a' ha'
  change E' (modelRing a a' h z) = algebraMap k K (E z)
  refine LeanK6.Power.Half.Double.induction (p:=fun z =>
    E' (modelRing a a' h z) = algebraMap k K (E z)) ?_ ?_ ?_ ?_ ?_ z
  · intro r
    rw [modelRing_scalar,AlgHom.commutes,AlgHom.commutes]
    rfl
  · intro i
    rw [modelRing_genR]
    have q := (DoubleOperations.r_model a ha sa (splitBasis e)).eps i
    have q' := (DoubleOperations.r_model a' ha' sa' (splitBasis E₁)).eps i
    change E (genR t (read a) i) = _ at q
    change E' (genR t (read a') i) = _ at q'
    rw [q,q']
    change GroundField.counit (read a') i = _
    rw [h]
    rfl
  · intro i
    rw [modelRing_genA]
    have q := (DoubleOperations.a_model a ha sa (splitBasis e)).eps i
    have q' := (DoubleOperations.a_model a' ha' sa' (splitBasis E₁)).eps i
    change E (genA t (read a) i) = _ at q
    change E' (genA t (read a') i) = _ at q'
    rw [q,q']
    exact (map_natCast (algebraMap k K) _).symm
  · intro x y hx hy
    rw [map_mul,map_mul,hx,hy,map_mul,map_mul]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]

theorem model_cross :
    letI := DoubleOperations.hopf a ha sa (splitBasis e)
    letI := DoubleOperations.hopf a' ha' sa' (splitBasis E₁)
    F₂ (Rmatrix a ha sa (splitBasis e)).raw =
      (Rmatrix a' ha' sa' (splitBasis E₁)).raw := by
  letI := DoubleOperations.hopf a ha sa (splitBasis e)
  letI := DoubleOperations.hopf a' ha' sa' (splitBasis E₁)
  unfold Rmatrix canonical Crossing.reindex Crossing.raw
  simp only [map_sum, TensorProduct.map_tmul, modelMap_apply]
  congr 1
  funext i
  simp only [Function.comp_apply, universal, modelRing_genA, modelRing_genR]

end Coalgebra

section OrdinaryWord
variable [Algebra k K] {H' : Type} [Ring H'] [HopfAlgebra K H']
  {n : ℕ} {d : Fin n → ℕ}
  (a : Basis ι k H) (a' : Basis ι K H')
  (ha : Fits a t) (ha' : Fits a' t)
  (sa : Function.Involutive (HopfAlgebra.antipode k (A:=H)))
  (sa' : Function.Involutive (HopfAlgebra.antipode K (A:=H')))
  (h : read a' = algebraMap k K ∘ read a)
  (e : Presented t (read a) ≃ₐ[k] SplitAlg k d)

def wordChange :
    let e' := modelSplit a a' h ha ha' e
    letI := DoubleOperations.hopf a ha sa (splitBasis e)
    letI := DoubleOperations.hopf a' ha' sa' (splitBasis e')
    RibbonOperators.WordChange (algebraMap k K) e e' (Rmatrix a ha sa (splitBasis e))
      (Rmatrix a' ha' sa' (splitBasis e')) := by
  letI := DoubleOperations.hopf a ha sa (splitBasis e)
  letI := DoubleOperations.hopf a' ha' sa' (splitBasis (modelSplit a a' h ha ha' e))
  exact ⟨modelMap a a' h, modelSplit_coord a a' h ha ha' e,
    model_comul a a' ha ha' sa sa' h e, model_counit a a' ha ha' sa sa' h e,
    model_cross a a' ha ha' sa sa' h e⟩

def specializedSplit :
    letI := inputHopf (K:=K) a ha
    Presented t (read (inputBasis (K:=K) a)) ≃ₐ[K] SplitAlg K d := by
  letI := inputHopf (K:=K) a ha
  exact modelSplit a (inputBasis (K:=K) a) (input_read (K:=K) a ha) ha (input_fits (K:=K) a ha) e

def specialize :
    letI := inputHopf (K:=K) a ha
    let b := inputBasis (K:=K) a
    let hb := input_fits (K:=K) a ha
    let sb := input_involutive (K:=K) a ha sa
    let e' := specializedSplit (K:=K) a ha e
    letI := DoubleOperations.hopf a ha sa (splitBasis e)
    letI := DoubleOperations.hopf b hb sb (splitBasis e')
    RibbonOperators.WordChange (algebraMap k K) e e' (Rmatrix a ha sa (splitBasis e))
      (Rmatrix b hb sb (splitBasis e')) := by
  letI := inputHopf (K:=K) a ha
  exact wordChange a (inputBasis (K:=K) a) ha (input_fits (K:=K) a ha) sa
    (input_involutive (K:=K) a ha sa) (input_read (K:=K) a ha) e

end OrdinaryWord

end LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
end
