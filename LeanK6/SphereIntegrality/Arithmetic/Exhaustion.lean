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

public import LeanK6.SphereIntegrality.Arithmetic.Exhaust
public import LeanK6.SphereIntegrality.Arithmetic.Constituents
public import LeanK6.SphereIntegrality.Arithmetic.SimpleMeridians

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# From a finite list of companions to the lattice in §4.6

Given compatible companions on good fibers, the determinant, local
monodromy and cohomological conditions allow the finite-character
argument to produce a projective form on each simple constituent.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent Crossing
set_option maxHeartbeats 490000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 160000

variable {Γ : Type} [Group Γ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {s : Set Γ} {r : ℕ} [NeZero r]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure s = H)

include gen in
theorem Eligible.determinant {τ : Γ →* End ℂ V} (h : Eligible s r τ) :
    (Set.range (Adjoint.detChar τ)).Finite := by
  apply finite_character H _ s gen r (NeZero.ne r)
  intro t ht
  rw [← map_pow]
  apply Units.ext
  change LinearMap.det (τ (t^r)) = 1
  have e : τ (t^r) = 1 := h.power ⟨t,ht⟩
  rw [e, map_one]

include gen in
theorem Eligible.projective [Group.FG Γ] [Nontrivial V] {τ : Γ →* End ℂ V}
    (h : Eligible s r τ) (input : Transport s r V) : Common.ProjectiveForm τ := by
  letI : Monoid.FG Γ := Group.fg_iff_monoid_fg.mp inferInstance
  refine projective_on_companions s r V (NeZero.pos r) H gen τ h ?_ input
  intro x
  exact Eligible.determinant H gen (select_eligible s r V x)

variable (N : Subgroup Γ) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ψ : (Γ ⧸ N) →* End ℂ V)
    (rigid : Rigid (Adjoint.dualAction (Adjoint.conjAction ψ)))
    (ordered : ((ordinary (ψ.comp (QuotientGroup.mk' N))).pull H.subtype).SplitAction)

include gen rels ord rigid ordered

theorem simple_conditions (w : Simple (ψ.comp (QuotientGroup.mk' N))) :
    Eligible s r w.act ∧ (Set.range (Adjoint.detChar w.act)).Finite ∧
    (∀ i, (Set.range (w.act.comp (meridian s i))).Finite) ∧
    Cochain.localKernel (Adjoint.adj w.act) (axes (fun _ : s => 1) (meridian s)) = ⊥ := by
  obtain ⟨powers,fin,van⟩ := simple_peripheral H N rels ord ψ rigid ordered w
  have ready : Eligible s r w.act :=
    ⟨Constituent.Extension.Simple.act_irred w, powers, rigid_of_parabolic w.act s H gen fin van⟩
  exact ⟨ready, Eligible.determinant H gen ready, fin, van⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
