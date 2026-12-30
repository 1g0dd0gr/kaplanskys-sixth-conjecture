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

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 824–826. First cohomology of an abelian sheaf on a space.
We use Mathlib's derived-category definition `Sheaf.H`. The first step
of any injective resolution represents every class by a global section
of its first cokernel, modulo the sections with global lifts.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

abbrev Sh (X : Type u) [TopologicalSpace X] :=
  Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

abbrev abSheafify (X : Type u) [TopologicalSpace X] :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := by infer_instance

attribute [scoped instance 1900] abSheafify

abbrev abWeakSheafify (X : Type u) [TopologicalSpace X] :
    HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := by infer_instance

attribute [scoped instance 1900] abWeakSheafify

abbrev abSheafAbelian (X : Type u) [TopologicalSpace X] : Abelian (Sh X) := by infer_instance

attribute [scoped instance 1900] abSheafAbelian

variable {X : Type u} [TopologicalSpace X]

scoped instance sheafInjectives (X : Type u) [TopologicalSpace X] : EnoughInjectives (Sh X) := by
  infer_instance

scoped instance sheafExt (X : Type u) [TopologicalSpace X] : HasExt.{u} (Sh X) :=
  hasExt_of_enoughInjectives (Sh X)

/-- First cohomology in Mathlib's Ext convention. -/
abbrev First (F : Sh X) : Type u := Sheaf.H.{u} F 1

abbrev Sec (F : Sh X) (U : Opens X) := F.obj.obj (op U)
abbrev Global (F : Sh X) := Sec F ⊤
abbrev ZSheaf (X : Type u) [TopologicalSpace X] : Sh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

abbrev evalOne (A : AddCommGrpCat.{u}) := AddCommGrpCat.uliftZMultiplesAddEquiv A

def zAdj (X : Type u) [TopologicalSpace X] :=
  constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop

scoped instance constAdditive (X : Type u) [TopologicalSpace X] :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive := by
  unfold constantSheaf
  letI : (Functor.const (Opens X)ᵒᵖ (C := AddCommGrpCat.{u})).Additive :=
    ⟨NatTrans.ext (by funext U; rfl)⟩
  infer_instance

/-- Hom from the constant integer sheaf is naturally evaluation at the top open. -/
def globalEquiv (F : Sh X) : (ZSheaf X ⟶ F) ≃+ Global F :=
  ((zAdj X).homAddEquiv _ F).trans (evalOne _)

theorem globalEquiv_natural {F G : Sh X} (f : F ⟶ G) (t : ZSheaf X ⟶ F) :
    globalEquiv G (t ≫ f) = f.hom.app (op ⊤) (globalEquiv F t) := by
  change evalOne _ ((zAdj X).homEquiv _ G (t ≫ f)) = _
  rw [Adjunction.homEquiv_naturality_right]
  rfl

section Boundary

variable {S : ShortComplex (Sh X)} (h : S.ShortExact)

/-- Connecting map on global sections. -/
def delta : Global S.X₃ →+ First S.X₁ :=
  (h.extClass.postcomp (ZSheaf X) (zero_add 1)).comp
    ((globalEquiv S.X₃).symm.trans Ext.addEquiv₀.symm).toAddMonoidHom

theorem delta_apply (t : Global S.X₃) :
    delta h t = (Ext.mk₀ ((globalEquiv S.X₃).symm t)).comp h.extClass (zero_add 1) := rfl

theorem delta_surjective [Injective S.X₂] : Function.Surjective (delta h) := by
  intro e
  obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₁ (ZSheaf X) h e
    (Ext.eq_zero_of_injective (n := 0) _) (zero_add 1)
  refine ⟨globalEquiv S.X₃ (Ext.homEquiv₀ t), ?_⟩
  rw [delta_apply, AddEquiv.symm_apply_apply, Ext.mk₀_homEquiv₀_apply]
  exact ht

theorem delta_eq_zero_iff (t : Global S.X₃) :
    delta h t = 0 ↔ ∃ s : Global S.X₂, S.g.hom.app (op ⊤) s = t := by
  rw [delta_apply]
  constructor
  · intro ht
    obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₃ (ZSheaf X) h
      (Ext.mk₀ ((globalEquiv S.X₃).symm t)) (zero_add 1) ht
    refine ⟨globalEquiv S.X₂ (Ext.homEquiv₀ u), ?_⟩
    rw [← globalEquiv_natural, ← AddEquiv.eq_symm_apply]
    apply (Ext.mk₀_bijective _ _).injective
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hu
  · rintro ⟨s, rfl⟩
    obtain ⟨u, rfl⟩ := (globalEquiv S.X₂).surjective s
    rw [← globalEquiv_natural, AddEquiv.symm_apply_apply,
      ← Ext.mk₀_comp_mk₀_assoc, h.comp_extClass, Ext.comp_zero]

end Boundary

variable {F I : Sh X} (i : F ⟶ I)

abbrev cokernelSeq := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)

theorem cokernelExact [Mono i] : (cokernelSeq i).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)

abbrev boundary [Mono i] : Global (cokernel i) →+ First F := delta (cokernelExact i)

theorem boundary_surjective [Mono i] [Injective I] : Function.Surjective (boundary i) :=
  delta_surjective (cokernelExact i)

theorem boundary_eq_zero_iff [Mono i] (t : Global (cokernel i)) :
    boundary i t = 0 ↔ ∃ s : Global I, (cokernel.π i).hom.app (op ⊤) s = t :=
  delta_eq_zero_iff (cokernelExact i) t


end LeanK6.PeriodMaps.Sphere.Geo.Derived
