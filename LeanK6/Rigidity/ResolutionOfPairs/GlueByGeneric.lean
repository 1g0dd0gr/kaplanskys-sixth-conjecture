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

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

/-!
# Identifying schemes by affine charts with a shared generic point

The charts are reduced and each has a dominant map from the same scheme.
If these points agree after embedding the charts into two separated
schemes over a base, then the chart identifications agree on overlaps.
Gluing in both directions gives an isomorphism over the base.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {I : Type} {X Y S W : Scheme.{0}} (π : X ⟶ S) (ρ : Y ⟶ S)
    (A : I → Scheme.{0}) [∀ i, IsReduced (A i)]
    (p : ∀ i, W ⟶ A i) [∀ i, IsDominant (p i)]
    (u : ∀ i, A i ⟶ X) [∀ i, IsOpenImmersion (u i)]
    (v : ∀ i, A i ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
theorem glue_by_dominant [IsSeparated ρ]
    (hu : ∀ x : X, ∃ i, x ∈ Set.range (u i))
    (hbase : ∀ i, u i ≫ π = v i ≫ ρ)
    (hX : ∀ i l, p i ≫ u i = p l ≫ u l) (hY : ∀ i l, p i ≫ v i = p l ≫ v l) :
    ∃ f : X ⟶ Y, f ≫ ρ = π ∧ ∀ i, u i ≫ f = v i := by
  let 𝒰 : X.OpenCover := .mkOfCovers I A u hu
  have hc (i l : I) :
      pullback.fst (u i) (u l) ≫ v i = pullback.snd (u i) (u l) ≫ v l := by
    let q := pullback.lift (p i) (p l) (hX i l)
    have : IsDominant (q ≫ pullback.fst (u i) (u l)) := by
      rw [show q ≫ pullback.fst (u i) (u l) = p i from pullback.lift_fst _ _ _]
      infer_instance
    have : IsDominant q :=
      IsDominant.of_comp_of_isOpenImmersion q (pullback.fst (u i) (u l))
    have : IsReduced (pullback (u i) (u l)) :=
      isReduced_of_isOpenImmersion (pullback.fst (u i) (u l))
    refine ext_of_isDominant_of_isSeparated ρ ?_ q ?_
    · rw [Category.assoc,Category.assoc,← hbase i,← hbase l,pullback.condition_assoc]
    · unfold q
      rw [← Category.assoc, ← Category.assoc,
        pullback.lift_fst, pullback.lift_snd, hY]
  let f := 𝒰.glueMorphisms v hc
  have hf (i : I) : u i ≫ f = v i := 𝒰.ι_glueMorphisms v hc i
  refine ⟨f,𝒰.hom_ext _ _ ?_,hf⟩
  intro i
  change u i ≫ f ≫ ρ = u i ≫ π
  rw [← Category.assoc,hf,hbase]

set_option backward.isDefEq.respectTransparency false in
theorem iso_by_dominant [IsSeparated π] [IsSeparated ρ] [∀ i, IsOpenImmersion (v i)]
    (hu : ∀ x : X, ∃ i, x ∈ Set.range (u i))
    (hv : ∀ y : Y, ∃ i, y ∈ Set.range (v i))
    (hbase : ∀ i, u i ≫ π = v i ≫ ρ)
    (hX : ∀ i l, p i ≫ u i = p l ≫ u l) (hY : ∀ i l, p i ≫ v i = p l ≫ v l) :
    ∃ f : X ≅ Y, f.hom ≫ ρ = π ∧ ∀ i, u i ≫ f.hom = v i := by
  obtain ⟨f,hf,hfu⟩ := glue_by_dominant π ρ A p u v hu hbase hX hY
  obtain ⟨g,_,hgv⟩ := glue_by_dominant ρ π A p v u hv (fun i => (hbase i).symm) hY hX
  let 𝒰 : X.OpenCover := .mkOfCovers I A u hu
  let 𝒱 : Y.OpenCover := .mkOfCovers I A v hv
  refine ⟨⟨f,g,𝒰.hom_ext _ _ ?_,𝒱.hom_ext _ _ ?_⟩,hf,hfu⟩
  · intro i
    change u i ≫ f ≫ g = u i ≫ 𝟙 _
    rw [← Category.assoc,hfu,hgv,Category.comp_id]
  · intro i
    change v i ≫ g ≫ f = v i ≫ 𝟙 _
    rw [← Category.assoc,hgv,hfu,Category.comp_id]

end ResolutionCharts
end
