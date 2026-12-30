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

public import LeanK6.Rigidity.Cohomology.Restrict
public import LeanK6.Rigidity.Cohomology.Boundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Flat sections of the atlas commute with restriction by open embeddings and with change
of source by a homeomorphism. The latter isomorphism lives on the ambient
compactification and therefore identifies the direct images at boundary points as
well.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC

universe u v

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 5200

variable {X Y Z V : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V] {I : Type v}

theorem isIso_of_sections {F G : Sh X} (f : F ⟶ G)
    (h : ∀ U, Function.Bijective (f.hom.app (op U))) : IsIso f := by
  have m : Mono f := mono_of_sections f fun U => (h U).injective
  have e : Epi f := by
    apply epi_of_lifts
    intro U t x hx
    obtain ⟨s, hs⟩ := (h U).surjective t
    refine ⟨U, hx, le_rfl, s, ?_⟩
    rw [res_id, hs]
  exact isIso_of_mono_of_epi f

variable (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (f : C(Z, X)) (hf : IsOpenEmbedding f)

/-- Pulling the charts back gives the restriction of the sheaf of
flat sections to the open subspace. -/
def chartMap : (restrict f hf).obj (localSystem D) ⟶ localSystem (D.pullback f) :=
  components _ _ (fun U => AddCommGrpCat.ofHom
    (precompose D f (imageOpen f hf U) U (fun x hx => ⟨x, hx, rfl⟩)).toAddMonoidHom)
    (fun _ _ => rfl)

theorem chartMap_isIso : IsIso (chartMap D f hf) := by
  apply isIso_of_sections
  intro U
  exact chart_bijective D f hf (imageOpen f hf U) U (fun x hx => ⟨x, hx, rfl⟩) Set.Subset.rfl

def chartIso : (restrict f hf).obj (localSystem D) ≅ localSystem (D.pullback f) :=
  letI := chartMap_isIso D f hf
  asIso (chartMap D f hf)

variable (j : C(X, Y))

/-- A change of parametrization on the open part of a compactification. -/
def precomposeMap : directImage D j ⟶ directImage (D.pullback f) (j.comp f) :=
  components _ _ (fun U => AddCommGrpCat.ofHom
    (precompose D f (pre j U) (pre (j.comp f) U) (fun _ hx => hx)).toAddMonoidHom)
    (fun _ _ => rfl)

include hf in
theorem precomposeMap_isIso (onto : Function.Surjective f) :
    IsIso (precomposeMap D f j) := by
  apply isIso_of_sections
  intro U
  apply chart_bijective D f hf (pre j U) (pre (j.comp f) U) (fun _ hx => hx)
  intro x hx
  obtain ⟨z, rfl⟩ := onto x
  exact ⟨z, hx, rfl⟩

def changeSource (e : Z ≃ₜ X) :
    directImage D j ≅ directImage (D.pullback e.toContinuousMap) (j.comp e.toContinuousMap) :=
  letI := precomposeMap_isIso D e.toContinuousMap e.isOpenEmbedding j e.surjective
  asIso (precomposeMap D e.toContinuousMap j)

end LeanK6.PeriodMaps.Sphere.Geo.Derived
