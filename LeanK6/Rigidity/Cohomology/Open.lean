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

public import LeanK6.Rigidity.Cohomology.Base
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 825–826. Basic section calculations for a short exact sequence
of abelian sheaves. Sections are left exact on any open. Lifting along
an epimorphism is possible on neighborhoods of each point.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 35000
set_option synthInstance.maxSize 500
set_option maxRecDepth 5000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev res (F : Sh X) {U V : Opens X} (h : U ≤ V) : Sec F V ⟶ Sec F U :=
  F.obj.map (homOfLE h).op

theorem res_res (F : Sh X) {U V W : Opens X} (h : U ≤ V) (k : V ≤ W) (s : Sec F W) :
    res F h (res F k s) = res F (h.trans k) s := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  rfl

theorem res_map {F G : Sh X} (f : F ⟶ G) {U V : Opens X} (h : U ≤ V) (s : Sec F V) :
    res G h (f.hom.app (op V) s) = f.hom.app (op U) (res F h s) := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, f.hom.naturality]

private abbrev atOpen (U : Opens X) : Sh X ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)

theorem mono_sections {F G : Sh X} (f : F ⟶ G) [Mono f] (U : Opens X) :
    Function.Injective (f.hom.app (op U)) :=
  (AddCommGrpCat.mono_iff_injective ((atOpen U).map f)).mp (inferInstance)

theorem exact_sections {S : ShortComplex (Sh X)} (h : S.ShortExact) (U : Opens X)
    (t : Sec S.X₂ U) (e : S.g.hom.app (op U) t = 0) :
    ∃ s : Sec S.X₁ U, S.f.hom.app (op U) s = t := by
  have a := h.exact.map_of_mono_of_preservesKernel (atOpen U) h.mono_f (by infer_instance)
  exact ((S.map (atOpen U)).ab_exact_iff.mp a) t e

theorem epi_local_lift {F G : Sh X} (f : F ⟶ G) [Epi f] {V : Opens X} (s : Sec G V)
    (x : X) (hx : x ∈ V) :
    ∃ U : Opens X, x ∈ U ∧ ∃ h : U ≤ V, ∃ t : Sec F U, f.hom.app (op U) t = res G h s := by
  have a := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mpr inferInstance
  have b : TopCat.Presheaf.IsLocallySurjective (X := TopCat.of X) f.hom := a
  obtain ⟨U, h, ⟨t, ht⟩, hxU⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of X) f.hom).mp b V s x hx
  exact ⟨U, hxU, h, t, ht⟩

end LeanK6.PeriodMaps.Sphere.Geo.Derived
