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

public import LeanK6.Rigidity.Cohomology.Geometry.BoundaryLoops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Finite joint monodromy for End₀ and vanishing of the parabolic degree-one group on the
family of boundary charts.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module Constituent Crossing
set_option maxHeartbeats 530000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {Γ : Type*} [Group Γ]

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]
variable (τ : Γ →* Module.End K V) (s : Set Γ) (D : Charts Γ)
variable (fin : ∀ i, (Set.range (τ.comp (meridian s i))).Finite)
include fin

theorem adj_finite (t : s) :
    (Set.range ((Adjoint.adj τ).comp (meridian s t))).Finite := by
  obtain ⟨m,hm,ho⟩ := (torsion τ s fin t t.property).exists_pow_eq_one
  letI : NeZero m := ⟨hm.ne'⟩
  apply finite_image m
  intro i
  rw [MonoidHom.comp_apply,meridian_axis]
  exact Adjoint.adj_power τ _ m ho

omit [Nontrivial V] [FiniteDimensional K V] [CharZero K] in
theorem quasi_unipotent (lift : Lifts s D) (i : D.I) (z : Loops (D.dim i)) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent (τ (D.loops i z) ^ m - 1) := by
  obtain ⟨m,hm,ho⟩ := (finite_order _ (chart_finite τ s D fin lift i) z).exists_pow_eq_one
  refine ⟨m,hm,?_⟩
  rw [MonoidHom.comp_apply] at ho
  rw [ho,sub_self]
  exact ⟨1,pow_one 0⟩

theorem parabolic (lift : Lifts s D) (sees : Detects s D)
    (rigid : Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : s => 1) (meridian s)) = ⊥) :
    Cochain.localKernel (Adjoint.adj τ) (axes D.dim D.loops) = ⊥ :=
  eq_bot_iff.mpr ((local_le _ s D (adj_finite τ s fin) lift sees).trans_eq rigid)

theorem parabolic_crossings (lift : Lifts s D) (sees : Detects s D)
    (rigid : Cochain.localKernel (Adjoint.adj τ) (axes (fun _ : s => 1) (meridian s)) = ⊥) :
    Cochain.localKernel (Adjoint.adj τ) D.loops = ⊥ := by
  rw [only_axes _ D.dim D.loops (chart_orders _ s D (adj_finite τ s fin) lift)]
  exact parabolic τ s D fin lift sees rigid

end LeanK6.PeriodMaps.Sphere.LocalSystems
