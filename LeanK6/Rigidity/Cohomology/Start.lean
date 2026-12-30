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

public import LeanK6.Rigidity.Cohomology.Global

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The first open in the Deligne filtration is the original space. A local
system transported by that homeomorphism agrees with the restriction of
its ordinary direct image to the first open.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary

open Derived

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 4800

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {L : Type*}
  {j : C(X, Y)} {d : ℕ} (A : Boundary j d)
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) L)

def toFirst : C(X, ↥(A.stage 0)) where
  toFun x := ⟨j x, A.stage_contains 0 x⟩
  continuous_toFun := j.continuous.subtype_mk _

theorem toFirst_open : IsOpenEmbedding A.toFirst :=
  IsOpenEmbedding.of_comp _ (A.includeStage_open 0) A.emb

theorem toFirst_onto : Function.Surjective A.toFirst := by
  intro y
  have hy : y.val ∈ Set.range j := by
    rw [← A.stage_zero]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

abbrev initialSheaf : Sh ↥(A.stage 0) := (Derived.push A.toFirst).obj (localSystem D)

def initialRestriction : (restrict A.toFirst A.toFirst_open).obj (A.initialSheaf D) ≅
    localSystem D := restrictPush _ _ _

theorem sourceOpen_zero (U : Opens ↥(A.stage 0)) : A.sourceOpen 0 U = pre A.toFirst U := by
  ext x
  constructor
  · rintro ⟨z, hz, e⟩
    change A.toFirst x ∈ U
    rwa [← (show z = A.toFirst x from Subtype.ext e)]
  · exact fun hx => ⟨A.toFirst x, hx, rfl⟩

theorem sourceOpen_mono {U W : Opens ↥(A.stage 0)} (h : U ≤ W) :
    A.sourceOpen 0 U ≤ A.sourceOpen 0 W := fun _ t => A.stageOpen_mono 0 h t

theorem pre_first_mono {U W : Opens ↥(A.stage 0)} (h : U ≤ W) :
    pre A.toFirst U ≤ pre A.toFirst W := fun _ t => h t

def initialMap : A.onStage D 0 ⟶ A.initialSheaf D :=
  components _ _ (fun U => res (localSystem D) (A.sourceOpen_zero U).ge) (by
    intro U W h s
    change res (localSystem D) (A.sourceOpen_zero U).ge
        (res (localSystem D) (A.sourceOpen_mono h) s) =
      res (localSystem D) (A.pre_first_mono h)
        (res (localSystem D) (A.sourceOpen_zero W).ge s)
    rw [res_res, res_res])

theorem initialMap_iso : IsIso (A.initialMap D) := by
  have bij (U : Opens ↥(A.stage 0)) :
      Function.Bijective ((A.initialMap D).hom.app (op U)) :=
    res_bijective_eq (localSystem D) (A.sourceOpen_zero U).ge (A.sourceOpen_zero U).symm
  have m : Mono (A.initialMap D) := mono_of_sections _ fun U => (bij U).injective
  have e : Epi (A.initialMap D) := by
    apply epi_of_lifts
    intro U t y hy
    obtain ⟨s, hs⟩ := (bij U).surjective t
    refine ⟨U, hy, le_rfl, s, ?_⟩
    rw [res_id]
    exact hs
  exact isIso_of_mono_of_epi _

end LeanK6.PeriodMaps.Sphere.Geo.SNC.Boundary
