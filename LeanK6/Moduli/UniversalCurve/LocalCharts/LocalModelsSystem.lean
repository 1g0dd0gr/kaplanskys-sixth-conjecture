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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsPointed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

variable (sec : ∀ i, s i ≫ p = 𝟙 B)

def labels (u : D ⟶ B) (i : Option (Fin m)) : D ⟶ Limits.pullback p u :=
  pullback.lift (u ≫ s i) (𝟙 _) (by rw [Category.assoc,sec,Category.comp_id,Category.id_comp])

theorem labels_base (u : D ⟶ B) (i : Option (Fin m)) :
    labels sec u i ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

theorem labels_source (u : D ⟶ B) (i : Option (Fin m)) :
    labels sec u i ≫ pullback.fst _ _ = u ≫ s i := pullback.lift_fst _ _ _

def SystemAt (u : D ⟶ B) : Prop :=
  ∃ C : Contraction.System (pullback.snd p u) (labels sec u), Classification.DegreeOne C

theorem PointedAt.system (h : PointedAt p s u) : SystemAt sec u := by
  obtain ⟨U,a,q,l⟩ := h
  obtain ⟨j,b,c⟩ := q.exists_lift (pullback.snd p u) (pullback.fst p u) pullback.condition.symm
  have w : IsPullback (pullback.snd p u) j (𝟙 _) U.p := by
    apply IsPullback.of_bot _ (by rw [Category.comp_id,b]) q
    rw [c,Category.id_comp]
    exact (IsPullback.of_hasPullback p u).flip
  have k (i) : labels sec u i ≫ j = 𝟙 D ≫ U.s i := by
    apply q.hom_ext
    · rw [Category.assoc,b,labels_base,Category.id_comp,U.isSection]
    · rw [Category.assoc,c,labels_source,Category.id_comp,l]
  exact ⟨U.axes.change w k,U.axes.change_degreeOne w k U.degree⟩

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]

theorem SystemAt.pointed (h : SystemAt sec u) : PointedAt p s u := by
  obtain ⟨C,d⟩ := h
  have q := (IsPullback.of_hasPullback p u).map (Over.forget _)
  let U : Pointed m D := {
    A := Limits.pullback p u
    p := pullback.snd p u
    s := labels sec u
    isSection := labels_base sec u
    flat := MorphismProperty.of_isPullback (P:=@Flat) q ‹Flat p.left›
    lfp := MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation) q ‹LocallyOfFinitePresentation p.left›
    proper := MorphismProperty.of_isPullback (P:=@IsProper) q ‹IsProper p.left›
    axes := C
    degree := d }
  exact ⟨U,pullback.fst p u,(IsPullback.of_hasPullback p u).flip,labels_source sec u⟩

theorem system_iff_pointed : SystemAt sec u ↔ PointedAt p s u :=
  ⟨SystemAt.pointed sec,PointedAt.system sec⟩

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
