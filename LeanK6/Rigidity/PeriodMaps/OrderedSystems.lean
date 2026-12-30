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

public import LeanK6.Rigidity.PeriodMaps.Constituent
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 6500
set_option maxRecDepth 4500

/-!
Semisimplicity of an endomorphism local system implies semisimplicity
of the representation. This applies to the ordered blocks.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Constituent

variable {k V W G H : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [Group G] [Group H]

theorem splitAction_transport (ρ : G →* Module.End k V) (τ : H →* Module.End k W)
    (e : V ≃ₗ[k] W) (hρ : (ordinary ρ).SplitAction)
    (fwd : ∀ g : G, ∃ h : H, ∀ v, e (ρ g v) = τ h (e v))
    (rev : ∀ h : H, ∃ g : G, ∀ v, e (ρ g v) = τ h (e v)) :
    (ordinary τ).SplitAction := by
  intro U hu
  let L := Submodule.orderIsoMapComap e
  have stable : Stable ρ (L.symm U) := by
    intro g v hv
    obtain ⟨h, eq⟩ := fwd g
    change e v ∈ U at hv
    change e (ρ g v) ∈ U
    rw [eq]
    exact hu h _ hv
  obtain ⟨C, hc, sc⟩ := hρ _ stable
  refine ⟨L C, ?_, ?_⟩
  · have cmp := L.isCompl hc
    rwa [L.apply_symm_apply] at cmp
  intro h w hw
  obtain ⟨g, eq⟩ := rev h
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  exact Submodule.mem_map.mpr ⟨ρ g v, sc g _ hv, eq v⟩

/-- Maps supported on the quotient by U and with values in U. -/
def quotientToSubspace (U : Submodule k V) : Submodule k (Module.End k V) where
  carrier := {f | ∀ v, f v ∈ U ∧ (v ∈ U → f v = 0)}
  zero_mem' := fun _ => ⟨U.zero_mem, fun _ => rfl⟩
  add_mem' := by
    intro f g hf hg v
    exact ⟨U.add_mem (hf v).1 (hg v).1, fun h => by
      rw [LinearMap.add_apply, (hf v).2 h, (hg v).2 h, add_zero]⟩
  smul_mem' := by
    intro a f hf v
    exact ⟨U.smul_mem a (hf v).1, fun h => by
      rw [LinearMap.smul_apply, (hf v).2 h, smul_zero]⟩

theorem ordered_of_endomorphisms (ρ : G →* Module.End k V)
    (h : (ordinary (Adjoint.conjAction ρ)).SplitAction) : (ordinary ρ).SplitAction := by
  intro U hu
  change Stable ρ U at hu
  let N := quotientToSubspace U
  have stable : Stable (Adjoint.conjAction ρ) N := by
    intro g f hf
    change ∀ v, f v ∈ U ∧ (v ∈ U → f v = 0) at hf
    intro v
    rw [Adjoint.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    refine ⟨hu g _ (hf _).1, fun hv => ?_⟩
    rw [(hf _).2 (hu g⁻¹ _ hv), map_zero]
  obtain ⟨B, hb⟩ := exists_isCompl U
  obtain ⟨C, hc, sc⟩ := h N stable
  let a := U.projection B hb
  have ma : a ∈ N ⊔ C := by rw [hc.sup_eq_top]; exact trivial
  obtain ⟨z, hz, P, hp, eq⟩ := Submodule.mem_sup.mp ma
  change ∀ v, z v ∈ U ∧ (v ∈ U → z v = 0) at hz
  have formula : P = a - z := eq_sub_iff_add_eq.mpr ((add_comm P z).trans eq)
  have image (v : V) : P v ∈ U := by
    rw [formula, LinearMap.sub_apply]
    exact U.sub_mem (Submodule.projection_apply_mem hb _) (hz _).1
  have ident (v : V) (hv : v ∈ U) : P v = v := by
    rw [formula, LinearMap.sub_apply, (hz v).2 hv, sub_zero]
    exact Submodule.projection_apply_left hb ⟨v, hv⟩
  have fixed (g : G) : Adjoint.conjAction ρ g P = P := by
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hc.disjoint
    · intro v
      rw [LinearMap.sub_apply, Adjoint.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      refine ⟨U.sub_mem (hu g _ (image _)) (image _), fun hv => ?_⟩
      rw [ident _ (hu g⁻¹ _ hv), ident _ hv, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, one_apply_eq_self, sub_self]
    exact C.sub_mem (sc g P hp) hp
  refine ⟨LinearMap.ker P, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_⟩
  · intro v hU hk
    exact (ident v hU).symm.trans hk
  · apply top_unique
    intro v _
    refine Submodule.mem_sup.mpr ⟨P v, image _, v - P v, ?_, (add_comm _ _).trans (sub_add_cancel _ _)⟩
    rw [LinearMap.mem_ker, map_sub, ident _ (image _), sub_self]
  intro g v hv
  change P v = 0 at hv
  change P (ρ g v) = 0
  rw [← fixed g, Adjoint.conj_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ← mul_apply_eq_comp (ρ g⁻¹) (ρ g), ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self, hv, map_zero]

end LeanK6.PeriodMaps.Constituent
end
