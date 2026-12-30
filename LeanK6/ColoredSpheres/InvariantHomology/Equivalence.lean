/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Full faithfulness on local modules when dim A² = dim J.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.LocalMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace RightAction
variable {A U V : Type*} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

variable (N : RightAction ρ β)
variable [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A]
  [Module.Finite k J] [IsSemisimpleRing J]
  (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

include H hs ht maximal in
theorem restrict_injective (hM : M.Local T) :
    Function.Injective (M.restrict N) := by
  intro f g e
  apply Subtype.ext
  ext x
  obtain ⟨z,rfl⟩ := (M.evaluation_bijective H hs ht maximal hM).2 x
  rw [natural,natural,e]

include H hs ht maximal in
theorem restrict_surjective (hM : M.Local T) :
    Function.Surjective (M.restrict N) := by
  intro f
  let e := M.evalEquiv H hs ht maximal hM
  have h : e.symm.toLinearMap ∈ M.Hom (free H (invSpace α)) :=
    inverse_mem _ _ e (M.evaluation_mem H)
  let g : M.Hom N := ⟨N.evaluation.comp ((f.rTensor A).comp e.symm.toLinearMap),
    comp_mem _ _ _ (N.evaluation_mem H) (comp_mem _ _ _ (freeMap_mem H f) h)⟩
  refine ⟨g,?_⟩
  ext x
  rw [restrict_apply]
  change N.evaluation ((f.rTensor A) (e.symm x.val)) = (f x).val
  have hx : e (x ⊗ₜ[k] (1:A)) = x.val := (M.evaluation_tmul x 1).trans (M.unit _)
  rw [← hx,e.symm_apply_apply,LinearMap.rTensor_tmul,N.evaluation_tmul,N.unit]

/-- Restricting to invariants is fully faithful on local modules.
Here the source alone needs to be local. -/
def restrictEquiv (hM : M.Local T) :
    M.Hom N ≃ₗ[k] (invSpace α →ₗ[k] invSpace β) :=
  LinearEquiv.ofBijective (M.restrict N)
    ⟨M.restrict_injective N H hs ht maximal hM,M.restrict_surjective N H hs ht maximal hM⟩

omit [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A] [Module.Finite k J]
  [IsSemisimpleRing J] in
theorem freeUnit_natural (f : U →ₗ[k] V) (x : U) :
    ((free H U).restrict (free H V) (freeMap H f)) (freeUnit H U x) = freeUnit H V (f x) :=
  Subtype.ext (LinearMap.rTensor_tmul _ _ _ _)

include hs ht maximal in
/-- Free induction from vector spaces is also fully faithful. -/
theorem freeMap_bijective : Function.Bijective
    (freeMap H (U:=U) (V:=V)) := by
  let e := freeUnitEquiv H U
  let d := freeUnitEquiv H V
  constructor
  · intro f g h
    ext x
    apply d.injective
    exact (freeUnit_natural H f x).symm.trans (by rw [h,freeUnit_natural]; rfl)
  · intro g
    let r := (free H U).restrict (free H V) g
    let f := d.symm.toLinearMap.comp (r.comp e.toLinearMap)
    refine ⟨f,(free H U).restrict_injective _ H hs ht maximal (free_local H U) ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (freeUnit_bijective H U).2 x
    rw [freeUnit_natural]
    exact d.apply_symm_apply (r (e y))

omit [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A] [Module.Finite k J]
  [IsSemisimpleRing J] in
/-- The unit-counit equation on the free module. -/
theorem free_triangle (z : U ⊗[k] A) :
    (free H U).evaluation ((freeUnit H U).rTensor A z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x a => rw [LinearMap.rTensor_tmul,evaluation_tmul,freeUnit_apply,free_tmul,one_mul]

omit [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A] [Module.Finite k J]
  [IsSemisimpleRing J] in
/-- The unit-counit equation on the invariant space. -/
theorem restrict_triangle (x : invSpace α) :
    ((free H (invSpace α)).restrict M ⟨M.evaluation,M.evaluation_mem H⟩)
      (freeUnit H (invSpace α) x) = x := by
  apply Subtype.ext
  rw [restrict_apply,freeUnit_apply]
  exact (M.evaluation_tmul x 1).trans (M.unit _)

end RightAction
end Divisibility.InvariantHomology
