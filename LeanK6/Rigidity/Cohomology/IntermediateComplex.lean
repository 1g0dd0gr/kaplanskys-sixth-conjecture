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

public import LeanK6.Rigidity.Cohomology.Construction
public import LeanK6.Rigidity.Cohomology.Transport
public import LeanK6.Rigidity.Cohomology.Localization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The unshifted intermediate extension on the ambient space in Mathlib's
derived category. The construction starts from the given local system,
uses arbitrary nonnegative injective representatives and applies smart
truncation at each normal-crossing stratum. Its output is unique up to
isomorphism and is the ordinary direct image in degree zero under the
finite-monodromy condition.
-/

noncomputable section

open CategoryTheory HomologicalComplex

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived

universe w

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 5000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L)

theorem includeLast_onto : Function.Surjective (A.includeStage d) := by
  intro y
  have h : y ∈ A.stage d := by rw [A.stage_top]; trivial
  exact ⟨⟨y, h⟩, rfl⟩

abbrev ambient (K : CochainComplex (Sh ↥(A.stage d)) ℕ) : CochainComplex (Sh Y) ℕ :=
  ((Derived.push (A.includeStage d)).mapHomologicalComplex (ComplexShape.up ℕ)).obj K

theorem ambient_comparison (h : A.IsMiddle D)
    {K : CochainComplex (Sh ↥(A.stage d)) ℕ} (a : A.Constructed D d K) :
    ∃ f : (CochainComplex.single₀ _).obj (directImage D j) ⟶ A.ambient K, QuasiIso f := by
  obtain ⟨g, q⟩ := A.constructed_comparison D h a
  exact totalComparison _ (A.includeStage_open d) A.includeLast_onto (directImage D j) g

variable [HasDerivedCategory.{w} (Sh Y)]

/-- An output of the Deligne construction, transported along the inclusion
of the final open (the entire space) and localized at quasi-isomorphisms. -/
def IsDeligneComplex (K : DerivedCategory (Sh Y)) : Prop :=
  ∃ I, A.Constructed D d I ∧ Nonempty (K ≅ derivedObject (A.ambient I))

theorem ambient_iso (h : A.IsMiddle D)
    {K : CochainComplex (Sh ↥(A.stage d)) ℕ} (a : A.Constructed D d K) :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj (directImage D j) ≅
      derivedObject (A.ambient K)) := by
  obtain ⟨f, q⟩ := A.ambient_comparison D h a
  exact ⟨derivedSingle _ ≪≫ derivedIso f⟩

theorem intermediate_iff (h : A.IsMiddle D) (K : DerivedCategory (Sh Y)) :
    A.IsDeligneComplex D K ↔
      Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj (directImage D j)) := by
  constructor
  · rintro ⟨I, a, ⟨e⟩⟩
    obtain ⟨f⟩ := A.ambient_iso D h a
    exact ⟨e ≪≫ f.symm⟩
  · rintro ⟨e⟩
    have a := A.constructed_single D h d le_rfl
    obtain ⟨f⟩ := A.ambient_iso D h a
    exact ⟨_, a, ⟨e ≪≫ f⟩⟩

/-- §4.6, lines 823–826. The comparison on the ambient space applies to
representatives in the derived category, in arbitrary degrees. -/
theorem intermediate_hyper (h : A.IsMiddle D)
    (v : Subsingleton (First (directImage D j))) :
    A.IsDeligneComplex D ((DerivedCategory.singleFunctor _ 0).obj (directImage D j)) ∧
    ∀ K : DerivedCategory (Sh Y), A.IsDeligneComplex D K →
      Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj (directImage D j)) ∧
        Subsingleton (HyperFirst K) := by
  refine ⟨(A.intermediate_iff D h _).mpr ⟨Iso.refl _⟩, ?_⟩
  intro K a
  obtain ⟨e⟩ := (A.intermediate_iff D h K).mp a
  exact ⟨⟨e⟩, hyper_of_iso e (hyper_single _ v)⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
