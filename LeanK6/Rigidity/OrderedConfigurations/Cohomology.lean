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

public import LeanK6.Rigidity.OrderedConfigurations.Equivalence
public import LeanK6.Rigidity.PeriodMaps.Cochain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps Cochain

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (e : H ≃* G)

def extendZ : Z (ρ.comp e.toMonoidHom) →ₗ[ℂ] Z ρ where
  toFun z := ⟨fun g => z.val (e.symm g),by
    intro g h
    dsimp only
    rw [map_mul,z.property (e.symm g) (e.symm h),MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.apply_symm_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend : H1 (ρ.comp e.toMonoidHom) →ₗ[ℂ] H1 ρ :=
  Submodule.mapQ _ _ (extendZ ρ e) (by
    rintro z ⟨v,rfl⟩
    refine ⟨v,Subtype.ext (funext fun g => ?_)⟩
    change v - ρ g v = v - ρ (e (e.symm g)) v
    rw [e.apply_symm_apply])

def pullEquiv : H1 ρ ≃ₗ[ℂ] H1 (ρ.comp e.toMonoidHom) :=
  LinearEquiv.ofLinearMap (Cochain.restrict ρ e.toMonoidHom) (extend ρ e)
    (by
      apply LinearMap.ext
      intro b
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ b
      refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun h => ?_))
      exact congrArg z.val (e.symm_apply_apply h))
    (by
      apply LinearMap.ext
      intro b
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ b
      refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => ?_))
      exact congrArg z.val (e.apply_symm_apply g))

theorem restriction_finite (S : Subgroup G) [Finite (G ⧸ S)] (a : H1 ρ) :
    Cochain.restrict ρ S.subtype a = 0 ↔ a = 0 := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  constructor
  · intro k
    exact (class_zero (rep ρ z)).mpr ((rep ρ z).finite_index S
      ((restriction_zero (rep ρ z) S.subtype).mp k))
  · exact fun h => by rw [h,map_zero]

end LeanK6.Divisibility.Ordered
end

