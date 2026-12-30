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

public import LeanK6.SphereIntegrality.Arithmetic.Finite
public import LeanK6.SphereIntegrality.Arithmetic.Character

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Transferring simplicity and separation via weight zero. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent Constituent.Extension
variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
  (ρ θ : Γ →* End K V)

def HZero : Submodule K (End K V) where
  carrier := {u | ∀ g x, u (ρ g x) = θ g (u x)}
  zero_mem' := by intro g x; simp
  add_mem' := by intro f h hf hh g x; simp [hf g x,hh g x]
  smul_mem' := by intro a f hf g x; simp [hf g x]

theorem scalar_le : Submodule.span K {(1 : End K V)} ≤ HZero ρ ρ := by
  rw [Submodule.span_singleton_le_iff_mem]
  intro g x; rfl

variable [Nontrivial V] [FiniteDimensional K V]

theorem hzero_one [IsAlgClosed K] (h : Irreducible ρ) :
    finrank K (HZero ρ ρ) = 1 := by
  have e : HZero ρ ρ = Submodule.span K {(1 : End K V)} := by
    refine le_antisymm ?_ (scalar_le ρ)
    intro T hT
    obtain ⟨a,ha⟩ := schur_scalar h T hT
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  rw [e, finrank_span_singleton one_ne_zero]

theorem irreducible_of_one (h : finrank K (HZero ρ ρ) = 1)
    (s : (ordinary ρ).SplitAction) : Irreducible ρ := by
  have e := Submodule.eq_of_le_of_finrank_eq (scalar_le ρ)
    ((finrank_span_singleton one_ne_zero).trans h.symm)
  intro W hw hn
  obtain ⟨U,hc,hu⟩ := s W hw
  let P := W.projection U hc
  have hp : P ∈ HZero ρ ρ := by
    intro g x
    exact LinearMap.congr_fun (Period.commute_projection W U hc (ρ g) (hw g) (hu g)).symm x
  rw [← e] at hp
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hp
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hax : (a-1) • x = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    exact (LinearMap.congr_fun ha x).trans (Submodule.projection_apply_left hc ⟨x,hx⟩)
  have ha1 : a = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hax).resolve_right h0)
  rw [ha1,one_smul] at ha
  refine top_unique (fun v _ => ?_)
  have p : P v ∈ W := Submodule.projection_apply_mem hc v
  rwa [← ha,Module.End.one_apply] at p

theorem hzero_eq_zero [CharZero K] [IsAlgClosed K] (hr : Irreducible ρ) (ht : Irreducible θ) :
    finrank K (HZero ρ θ) = 0 ↔ character ρ ≠ character θ := by
  rw [Submodule.finrank_eq_zero]
  constructor
  · intro e eq
    obtain ⟨u,hu⟩ := same_character ρ θ hr ht (congrFun eq)
    have h : u.toLinearMap ∈ HZero ρ θ := hu
    rw [e] at h
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact hx (u.injective ((LinearMap.congr_fun (show u.toLinearMap = 0 from h) x).trans
      (map_zero u).symm))
  · intro hn
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    by_contra h
    let u := LinearEquiv.ofBijective f (equivariant_bijective hr ht f h hf)
    apply hn
    funext g
    have eq : u.conj (ρ g) = θ g := by
      apply LinearMap.ext
      intro v
      obtain ⟨x,rfl⟩ := u.surjective v
      change u (ρ g (u.symm (u x))) = θ g (u x)
      rw [u.symm_apply_apply]
      exact hf g x
    exact (LinearMap.trace_conj' (ρ g) u).symm.trans (congrArg (LinearMap.trace K V) eq)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
