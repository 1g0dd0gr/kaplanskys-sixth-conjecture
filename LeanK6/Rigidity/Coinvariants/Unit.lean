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

public import LeanK6.Rigidity.Coinvariants.Invariant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {a : J →ₐ[ℂ] End ℂ X} {b : J →ₐ[ℂ] End ℂ Y} {q : X →ₗ[ℂ] Y} {B : Label ℂ J}

def homUnit (a : J →ₐ[ℂ] End ℂ X) : Submodule ℂ (ℂ →ₗ[ℂ] X) where
  carrier := {f | Equivariant (trivial (k:=ℂ)) a f}
  zero_mem' := by intro g x; rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  add_mem' := by
    intro f h u v g x
    rw [LinearMap.add_apply,LinearMap.add_apply,u g,v g,map_add]
  smul_mem' := by
    intro c f h g x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,h g,map_smul]

def fromUnit (a : J →ₐ[ℂ] End ℂ X) : homUnit a ≃ₗ[ℂ] invSpace a where
  toFun f := ⟨f.val 1,fun g => by rw [← f.property g,trivial_apply,← smul_eq_mul,map_smul]⟩
  invFun x := ⟨(LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight x.val,by
    intro g c
    rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,LinearMap.id_apply,
      LinearMap.id_apply,trivial_apply,map_smul,RibbonOperators.inv_apply,mul_smul,smul_comm]⟩
  left_inv f := by
    refine Subtype.ext (LinearMap.ext fun c => ?_)
    change c • f.val 1 = f.val c
    rw [← map_smul,smul_eq_mul,mul_one]
  right_inv x := Subtype.ext (one_smul ℂ x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def post (h : Equivariant a b q) : homUnit a →ₗ[ℂ] homUnit b where
  toFun f := ⟨q.comp f.val,fun g x => by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.property g,h g]⟩
  map_add' f g := Subtype.ext (LinearMap.ext fun x => map_add q (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (LinearMap.ext fun x => map_smul q c (f.val x))

variable (m : ℕ) (i : (pieces C T m).index)

abbrev pHom : homUnit ((multiAction C T m).src i) →ₗ[ℂ] homUnit (factors C T m i).act :=
  post (many C T m i).first

theorem pHom_value (f : homUnit ((multiAction C T m).src i)) :
    fromUnit _ (pHom C T m i f) = p C T m i (fromUnit _ f) := rfl

variable [IsSemisimpleRing J]

def overImage : homUnit (factors C T m i).act ≃ₗ[ℂ] LinearMap.range (quotientMap C T m i) :=
  (fromUnit _).trans (equivalence C T m i)

theorem quotient_value (f : homUnit ((multiAction C T m).src i)) :
    overImage C T m i (pHom C T m i f) = (quotientMap C T m i).rangeRestrict (fromUnit _ f) :=
  equivalence_p C T m i (fromUnit _ f)

theorem onto_hom (f : homUnit (factors C T m i).act) : ∃ h, pHom C T m i h = f := by
  refine ⟨(fromUnit _).symm (sectionMap C T m i (fromUnit _ f)),(fromUnit _).injective ?_⟩
  rw [pHom_value,LinearEquiv.apply_symm_apply,section_right]

theorem dual_quotient (u : Dual ℂ (LinearMap.range (quotientMap C T m i))) :
    (pHom C T m i).dualMap ((overImage C T m i).dualMap u) =
      (fromUnit _).dualMap (Canonical.uncutMap (quotientMap C T m i) u) :=
  LinearMap.ext (fun f => congrArg u (quotient_value C T m i f))

end LeanK6.Divisibility.Coinvariants
end
