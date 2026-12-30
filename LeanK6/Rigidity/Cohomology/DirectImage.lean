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

public import LeanK6.Rigidity.Cohomology.Open
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.PreservesSheafification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 825–826. The edge homomorphism
`H¹(Y,j_*F) → H¹(X,F)` for a continuous map `j : X → Y`.

For an injective embedding `i : F ⟶ I`, the degree-one terms of the
Leray construction are represented by sections of
`coker(j_*i) ↪ j_* coker(i)`. The inclusion follows from left exactness.
Both groups of boundaries come from the same sections of `I`, giving
injectivity. Each image class admits, near every point of Y, a lift
over the entire inverse image of an open neighborhood.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 35000
set_option synthInstance.maxSize 800
set_option maxRecDepth 5000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (j : C(X, Y))

abbrev pre (U : Opens Y) : Opens X := (Opens.map (TopCat.ofHom j)).obj U

private theorem continuousMapSite {A B : TopCat.{u}} (f : A ⟶ B) :
    Functor.IsContinuous.{u} (Opens.map f)
      (Opens.grothendieckTopology B) (Opens.grothendieckTopology A) := by infer_instance

private theorem flatMapSite {A B : TopCat.{u}} (f : A ⟶ B) :
    RepresentablyFlat (Opens.map f) := by infer_instance

scoped instance mapContinuous :
    Functor.IsContinuous.{u} (Opens.map (TopCat.ofHom j))
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  continuousMapSite (TopCat.ofHom j)

scoped instance mapFlat : RepresentablyFlat (Opens.map (TopCat.ofHom j)) :=
  flatMapSite (TopCat.ofHom j)

/-- The ordinary direct image functor on abelian sheaves. -/
abbrev push : Sh X ⥤ Sh Y :=
  (Opens.map (TopCat.ofHom j)).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

scoped instance pushZero : (push j).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

scoped instance pushAdj : (push j).IsRightAdjoint := by infer_instance

scoped instance pushLimits : PreservesFiniteLimits (push j) := by infer_instance

scoped instance pushMono : (push j).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_isRightAdjoint (push j)

scoped instance pullLimits : PreservesFiniteLimits
    ((Opens.map (TopCat.ofHom j)).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) :=
  Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
    (Opens.map (TopCat.ofHom j)) AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

private theorem injective_of_left_exact {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} [PreservesFiniteLimits L] (a : L ⊣ R)
    (I : D) [Injective I] : Injective (R.obj I) := by
  letI : L.PreservesMonomorphisms := preservesMonomorphisms_of_preservesLimitsOfShape L
  exact Injective.injective_of_adjoint a I

theorem push_injective (I : Sh X) [Injective I] : Injective ((push j).obj I) :=
  injective_of_left_exact
    ((Opens.map (TopCat.ofHom j)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)) I

abbrev sheafHasCokernel {A B : Sh X} (f : A ⟶ B) : HasCokernel f :=
  HasCokernels.has_colimit f

abbrev sheafHasKernel {A B : Sh X} (f : A ⟶ B) : HasKernel f :=
  HasKernels.has_limit f

attribute [scoped instance 1900] sheafHasCokernel sheafHasKernel

variable {F I : Sh X} (i : F ⟶ I) [Mono i]

/-- The inclusion of the image of the first pushed differential into
the sections of the first cokernel, used in the Leray edge. -/
abbrev compare : cokernel ((push j).map i) ⟶ (push j).obj (cokernel i) :=
  cokernelComparison i (push j)

theorem compare_mono : Mono (compare j i) := by
  have a := (cokernelExact i).exact.map_of_mono_of_preservesKernel (push j)
    (cokernelExact i).mono_f (by infer_instance)
  exact (((cokernelSeq i).map (push j)).exact_iff_mono_cokernel_desc).mp a

theorem compare_apply (U : Opens Y) (s : Sec I (pre j U)) :
    (compare j i).hom.app (op U) ((cokernel.π ((push j).map i)).hom.app (op U) s) =
      (cokernel.π i).hom.app (op (pre j U)) s := by
  have e := congrArg (fun f => f.hom.app (op U)) (π_comp_cokernelComparison i (push j))
  exact ConcreteCategory.congr_hom e s

abbrev compareGlobal : Global (cokernel ((push j).map i)) →+ Global (cokernel i) :=
  ((compare j i).hom.app (op ⊤)).hom

theorem compare_boundary_iff (s : Global (cokernel ((push j).map i))) :
    boundary i (compareGlobal j i s) = 0 ↔ boundary ((push j).map i) s = 0 := by
  rw [boundary_eq_zero_iff, boundary_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    letI := compare_mono j i
    apply mono_sections (compare j i) ⊤
    rw [compare_apply]
    exact ht
  · rintro ⟨t, rfl⟩
    exact ⟨t, (compare_apply j i ⊤ t).symm⟩

variable [Injective I]

theorem pushed_boundary_surjective : Function.Surjective (boundary ((push j).map i)) := by
  letI := push_injective j I
  exact boundary_surjective _

def leray : First ((push j).obj F) →+ First F :=
  (boundary ((push j).map i)).liftOfSurjective (pushed_boundary_surjective j i)
    ⟨(boundary i).comp (compareGlobal j i), fun s hs => (compare_boundary_iff j i s).mpr hs⟩

theorem leray_boundary (s : Global (cokernel ((push j).map i))) :
    leray j i (boundary ((push j).map i) s) = boundary i (compareGlobal j i s) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem leray_injective : Function.Injective (leray j i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨s, rfl⟩ := pushed_boundary_surjective j i a
  rw [leray_boundary] at ha
  exact (compare_boundary_iff j i s).mp ha

/-- Lifting over whole inverse images is the local vanishing condition
on representatives of classes in the image of the edge map. -/
theorem leray_local (a : First ((push j).obj F)) :
    ∃ t : Global (cokernel i), boundary i t = leray j i a ∧
      ∀ y : Y, ∃ U : Opens Y, y ∈ U ∧ ∃ s : Sec I (pre j U),
        (cokernel.π i).hom.app (op (pre j U)) s = res (cokernel i) le_top t := by
  obtain ⟨t, rfl⟩ := pushed_boundary_surjective j i a
  refine ⟨compareGlobal j i t, (leray_boundary j i t).symm, ?_⟩
  intro y
  obtain ⟨U, hy, hU, s, hs⟩ := epi_local_lift (cokernel.π ((push j).map i)) t y trivial
  refine ⟨U, hy, s, ?_⟩
  rw [← compare_apply, hs, ← res_map]
  rfl


end LeanK6.PeriodMaps.Sphere.Geo.Derived
