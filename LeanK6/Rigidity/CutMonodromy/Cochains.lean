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

public import LeanK6.Rigidity.PeriodMaps.Cochain

@[expose] public section
noncomputable section

namespace LeanK6.PeriodMaps.Cochain

variable {K V G H : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Group H]
    (ρ : G →* Module.End K V) (e : G ≃* H)

theorem restrict_equiv_bijective : Function.Bijective (restrict ρ e.symm.toMonoidHom) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk (resZ ρ e.symm.toMonoidHom b) =
      (0 : H1 (ρ.comp e.symm.toMonoidHom)) at hz
    rw [Submodule.Quotient.mk_eq_zero,LinearMap.mem_range] at hz ⊢
    obtain ⟨v,hv⟩ := hz
    refine ⟨v,Subtype.ext (funext fun g => ?_)⟩
    have h : v - ρ (e.symm (e g)) v = b.val (e.symm (e g)) :=
      congrFun (congrArg Subtype.val hv) (e g)
    rw [e.symm_apply_apply] at h
    exact h
  · intro z
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hc (g h : G) : b.val (e (g * h)) = b.val (e g) + ρ g (b.val (e h)) := by
      rw [map_mul,b.property]
      change b.val (e g) + ρ (e.symm (e g)) (b.val (e h)) = _
      rw [e.symm_apply_apply]
    let a : Z ρ := ⟨b.val ∘ e,hc⟩
    have he : resZ ρ e.symm.toMonoidHom a = b := by
      apply Subtype.ext
      funext h
      change b.val (e (e.symm h)) = b.val h
      rw [e.apply_symm_apply]
    refine ⟨Submodule.Quotient.mk a,?_⟩
    change Submodule.Quotient.mk (resZ ρ e.symm.toMonoidHom a) = _
    rw [he]

def changeGroup : H1 ρ ≃ₗ[K] H1 (ρ.comp e.symm.toMonoidHom) :=
  LinearEquiv.ofBijective (restrict ρ e.symm.toMonoidHom) (restrict_equiv_bijective ρ e)

theorem changeGroup_apply (z : H1 ρ) :
    changeGroup ρ e z = restrict ρ e.symm.toMonoidHom z := rfl

theorem changeGroup_mk (b : Z ρ) :
    changeGroup ρ e (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (resZ ρ e.symm.toMonoidHom b) := rfl

theorem changeGroup_cls (p : Period K G V) :
    changeGroup p.T e (cls p) = cls (p.pull e.symm.toMonoidHom) := rfl

end LeanK6.PeriodMaps.Cochain
end
