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

public import LeanK6.Rigidity.Cohomology.IntermediateComplex
public import LeanK6.Rigidity.Cohomology.Uniqueness
public import LeanK6.Rigidity.Cohomology.Intrinsic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 823–826. Betti rigidity via the first hypercohomology of the unshifted
intermediate extension. Uniqueness of the Deligne extension identifies this test with
the cohomology condition for each sheaf representative.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 5000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L)

/-- Vanishing of degree one for the output of the Deligne construction
in the standard derived category of sheaves of abelian groups. -/
def PeriodClasses : Prop :=
  letI := HasDerivedCategory.standard (Sh Y)
  (∃ K, A.IsDeligneComplex D K) ∧ ∀ K, A.IsDeligneComplex D K → Subsingleton (HyperFirst K)

theorem betti_iff (h : A.IsMiddle D) :
    A.PeriodClasses D ↔ Subsingleton (First (directImage D j)) := by
  letI := HasDerivedCategory.standard (Sh Y)
  constructor
  · intro v
    let M := directImage D j
    let K := (DerivedCategory.singleFunctor (Sh Y) 0).obj M
    have a : A.IsDeligneComplex D K := (A.intermediate_iff D h K).mpr ⟨Iso.refl _⟩
    have s : Subsingleton (HyperFirst K) := v.2 K a
    let e : First M ≃ HyperFirst K := Ext.homEquiv
    exact ⟨fun x y => e.injective (@Subsingleton.elim _ s (e x) (e y))⟩
  · intro v
    obtain ⟨a, b⟩ := A.intermediate_hyper D h v
    exact ⟨⟨_, a⟩, fun K u => (b K u).2⟩

theorem betti_iff_deligne (h : A.IsMiddle D) (M : Sh Y) (a : A.Deligne D M) :
    A.PeriodClasses D ↔ Subsingleton (Sheaf.H.{0} M 1) := by
  obtain ⟨e⟩ := A.deligne_iso D M a
  exact (A.betti_iff D h).trans ⟨first_iso e, first_iso e.symm⟩

/-- At finite local monodromy, the Betti condition is independent
of every auxiliary normal-crossing chart. -/
theorem betti_intrinsic {m : ℕ} (B : Boundary j m) (fin : FiniteAtBoundary j D) :
    A.PeriodClasses D ↔ B.PeriodClasses D := by
  have a := A.middle_of_joint D ((A.joint_intrinsic D).mpr fin)
  have b := B.middle_of_joint D ((B.joint_intrinsic D).mpr fin)
  exact (A.betti_iff D a).trans (B.betti_iff D b).symm

theorem betti_iff_all (fin : A.JointFinite D) :
    A.PeriodClasses D ↔ Nonempty (Boundary j d) ∧ (∀ B : Boundary j d, B.PeriodClasses D) :=
  ⟨fun h => ⟨⟨A⟩, fun B => (A.betti_intrinsic D B ((A.joint_intrinsic D).mp fin)).mp h⟩,
    fun h => h.2 A⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
