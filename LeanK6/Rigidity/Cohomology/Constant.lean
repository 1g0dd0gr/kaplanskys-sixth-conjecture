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

public import LeanK6.Rigidity.Cohomology.FlatCoordinates
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The flat section sheaf of a complex local system is a locally constant abelian sheaf.
We identify it on each chart with Mathlib's constant sheaf, constructed by sheafifying
the constant presheaf.
-/

noncomputable section

open CategoryTheory TopologicalSpace Filter Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u v

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 88000
set_option synthInstance.maxSize 2300
set_option maxRecDepth 5200

variable {X V : Type u} [TopologicalSpace X] [AddCommGroup V]

abbrev constant (X : Type u) [TopologicalSpace X] (V : Type u) [AddCommGroup V] : Sh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of V)

def inclusion (U : Opens X) : C(↥U, X) := ⟨Subtype.val, continuous_subtypeVal⟩

theorem inclusion_open (U : Opens X) : IsOpenEmbedding (inclusion U) :=
  U.isOpen.isOpenEmbedding_subtypeVal

/-- Ordinary local constancy with specified fiber. -/
def ConstantOnCharts (F : Sh X) (V : Type u) [AddCommGroup V] : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧
    Nonempty ((restrict (inclusion U) (inclusion_open U)).obj F ≅ constant ↥U V)

variable [Module ℂ V] {I : Type v} (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)
  (i : I) (cover : ∀ x, x ∈ D.U i)

include cover in
theorem frame_mono :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (frameMap D i cover) := by
  constructor
  intro U v w h x hx
  have e : v = w := frame_injective D i cover U.unop x hx h
  exact ⟨U.unop, 𝟙 _, e, hx⟩

include cover in
theorem frame_epi :
    TopCat.Presheaf.IsLocallySurjective (X := TopCat.of X) (frameMap D i cover) := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  obtain ⟨W, hw, k, v, hv⟩ := frame_local D i cover U s x hx
  exact ⟨W, k, ⟨v, hv⟩, hw⟩

include cover in
theorem frame_isIso :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
      (frameMap D i cover)) := by
  rw [← GrothendieckTopology.W_iff, GrothendieckTopology.W_iff_isLocallyBijective]
  exact ⟨frame_mono D i cover, frame_epi D i cover⟩

def trivialization (cover : ∀ x, x ∈ D.U i) : constant X V ≅ localSystem D :=
  letI := frame_isIso D i cover
  asIso ((presheafToSheaf _ _).map (frameMap D i cover)) ≪≫ (sheafificationIso _).symm

theorem flat_locally_constant : ConstantOnCharts (localSystem D) V := by
  intro x
  obtain ⟨i, hi⟩ := D.cov x
  let U : Opens X := ⟨D.U i, D.op i⟩
  exact ⟨U, hi, ⟨chartIso D (inclusion U) (inclusion_open U) ≪≫
    (trivialization (D.pullback (inclusion U)) i (fun x => x.property)).symm⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived
