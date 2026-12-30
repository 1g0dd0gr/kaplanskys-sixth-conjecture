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

public import LeanK6.Rigidity.Cohomology.Complex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Sectionwise descriptions of the augmented complexes in an open
normal-crossing chart.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 45000
set_option synthInstance.maxSize 700
set_option maxRecDepth 5000

variable {X : Type u} [TopologicalSpace X]

/-- Construct a sheaf morphism from its components. -/
def components (F G : Sh X) (a : ∀ U, Sec F U ⟶ Sec G U)
    (ha : ∀ {U V} (h : U ≤ V) (s : Sec F V), a U (res F h s) = res G h (a V s)) :
    F ⟶ G where
  hom := {
    app := fun U => a U.unop
    naturality := by
      intro U V h
      apply AddCommGrpCat.ext
      intro s
      exact ha h.unop.le s
  }

theorem eq_of_components {F G : Sh X} {a b : F ⟶ G}
    (h : ∀ U, ∀ s : Sec F U, a.hom.app (op U) s = b.hom.app (op U) s) : a = b := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact AddCommGrpCat.ext (h U.unop)

theorem comp_zero_of_components {F G H : Sh X} (a : F ⟶ G) (b : G ⟶ H)
    (h : ∀ U, ∀ s : Sec F U, b.hom.app (op U) (a.hom.app (op U) s) = 0) :
    a ≫ b = 0 :=
  eq_of_components h

theorem exact_of_sections {F G H : Sh X} (a : F ⟶ G) (b : G ⟶ H) (e : a ≫ b = 0)
    (h : ∀ U, ∀ s : Sec G U, b.hom.app (op U) s = 0 →
      ∃ t : Sec F U, a.hom.app (op U) t = s) :
    (ShortComplex.mk a b e).Exact := by
  apply exact_of_local
  intro U s hs x hx
  obtain ⟨t, rfl⟩ := h U s hs
  refine ⟨U, hx, le_rfl, t, ?_⟩
  change a.hom.app (op U) t = G.obj.map (𝟙 _) _
  rw [G.obj.map_id, ConcreteCategory.id_apply]


section Cycles

variable {A B C : Sh X} (d : B ⟶ C)

abbrev cyclesOn (U : Opens X) : AddSubgroup (Sec B U) :=
  (d.hom.app (op U)).hom.ker

variable (e : ∀ U : Opens X, Sec A U ≃+ (cyclesOn d U))
  (nat : ∀ {U V} (h : U ≤ V) (s : Sec A V),
    res B h (e V s).val = (e U (res A h s)).val)

def fromCycles : A ⟶ B :=
  components A B (fun U => AddCommGrpCat.ofHom
    ((cyclesOn d U).subtype.comp (e U).toAddMonoidHom))
    (fun h s => (nat h s).symm)

theorem fromCycles_mono : Mono (fromCycles d e nat) :=
  mono_of_sections _ fun U _ _ h => (e U).injective (Subtype.ext h)

theorem fromCycles_zero : fromCycles d e nat ≫ d = 0 :=
  comp_zero_of_components _ _ (fun U s => (e U s).property)

theorem fromCycles_exact : (ShortComplex.mk _ _ (fromCycles_zero d e nat)).Exact := by
  apply exact_of_sections
  intro U s h
  obtain ⟨t, ht⟩ := (e U).surjective ⟨s, h⟩
  exact ⟨t, congrArg Subtype.val ht⟩

end Cycles


theorem kernel_sections {A B : Sh X} (f : A ⟶ B) (U : Opens X) (t : Sec A U)
    (h : f.hom.app (op U) t = 0) :
    ∃ s : Sec (kernel f) U, (kernel.ι f).hom.app (op U) s = t := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have ex : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)
  let E : Sh X ⥤ AddCommGrpCat.{u} := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)
  have a := ex.map_of_mono_of_preservesKernel E (by dsimp [S]; infer_instance)
    (by dsimp [E]; infer_instance)
  exact ((S.map E).ab_exact_iff.mp a) t h

theorem local_of_exact {S : ShortComplex (Sh X)} (h : S.Exact)
    (U : Opens X) (t : Sec S.X₂ U) (e : S.g.hom.app (op U) t = 0)
    (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ ∃ k : V ≤ U, ∃ s : Sec S.X₁ V,
      S.f.hom.app (op V) s = res S.X₂ k t := by
  obtain ⟨a, rfl⟩ := kernel_sections S.g U t e
  have := S.exact_iff_epi_kernel_lift.mp h
  obtain ⟨V, hv, k, s, hs⟩ := epi_local_lift (kernel.lift S.g S.f S.zero) a x hx
  refine ⟨V, hv, k, s, ?_⟩
  rw [res_map, ← hs]
  exact (ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op V)) (kernel.lift_ι S.g S.f S.zero)) s).symm

end LeanK6.PeriodMaps.Sphere.Geo.Derived
