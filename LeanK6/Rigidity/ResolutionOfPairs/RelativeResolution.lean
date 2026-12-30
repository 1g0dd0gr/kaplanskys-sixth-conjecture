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

public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
public import Hironaka.Algebra.RegularSmooth.SingularLocus
public import Hironaka.Scheme.BlowUp.Composite
public import Hironaka.Scheme.BlowUp.Composite.Iso
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Hironaka.Scheme.BlowUpSequence.CompositeBlowUp
public import Hironaka.Scheme.Resolution.Defs
public import Hironaka.Scheme.Snc.RelativeDimensionConstant
public import LeanK6.Rigidity.ResolutionOfPairs.SchemeOpen
public import LeanK6.Rigidity.ResolutionOfPairs.StalkBoundary
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

/-!
# Resolution of a projective model relative to a smooth open

First resolve the integral model with a center disjoint from the given
smooth open. Then resolve the inverse image of the complement. Composing
the blowups gives one coherent center on the original model and an
isomorphism over that model. The support of the center lies in the
complement of the given open.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]

/-- Resolution away from the smooth locus followed by resolution of
the boundary. The second step uses the nowhere density of the inverse
image of the complement. -/
theorem exists_resolution_center_of_hironaka
    (desingularize : ∀ (X : AlgScheme k) [IsIntegral X.left],
      ∃ D : X.left.IdealSheafData,
        (D.support : Set X.left) = X.left.singularLocus ∧ AlgebraicGeometry.IsRegular D.blowUp)
    (principalize : ∀ (X : AlgScheme k) [Smooth X.hom] (W : X.left.IdealSheafData),
      IsNowhereDense (W.support : Set X.left) →
        ∃ S : Scheme.BlowUpSequence X.left,
          (∀ i : Fin S.length, AlgebraicGeometry.IsRegular (S.center i).subscheme) ∧ AlgebraicGeometry.IsRegular S.last ∧
          (∀ i : Fin S.length, ∀ x ∈ (S.center i).support,
            S.stageMap i.castSucc x ∈ W.support) ∧
          (W.comap S.composite).radical.IsInvertible ∧
          (W.comap S.composite).radical.IsSncBoundary)
    (V : Y.Opens) (hV : (V : Set Y).Nonempty)
    (hsm : V ≤ π.smoothLocus) :
    ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
      ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
        (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
        E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π) := by
  have hnoeth : IsNoetherian Y := by
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have := QuasiCompact.compactSpace_of_compactSpace π
    exact ⟨⟩
  let X : AlgScheme k := MorphismProperty.Over.mk _ π ⟨⟨⟩, inferInstance⟩
  have : IsIntegral X.left := inferInstanceAs (IsIntegral Y)
  have hd : ∃ D : Y.IdealSheafData,
      (D.support : Set Y) = Y.singularLocus ∧ AlgebraicGeometry.IsRegular D.blowUp :=
    desingularize X
  obtain ⟨D,hD,hreg⟩ := hd
  have hDV : ∀ y ∈ V, y ∉ D.support := by
    intro y hy
    change y ∉ (D.support : Set Y)
    rw [hD, Scheme.singularLocus_eq_compl_smoothLocus π]
    exact fun h => h (hsm hy)
  have hproperD : IsProper D.blowUpπ := blowUp.isProper_π D
  have hnD : IsNoetherian D.blowUp := blowUp.isNoetherian D
  let X' : AlgScheme k :=
    MorphismProperty.Over.mk _ (D.blowUpπ ≫ π) ⟨⟨⟩, inferInstance⟩
  have hsmD : Smooth X'.hom := (Scheme.smooth_iff_isRegular (D.blowUpπ ≫ π)).mpr hreg
  let W := vanishingIdeal (D.blowUpπ ⁻¹ᵁ V).compl
  have hW : (W.support : Set D.blowUp) = (D.blowUpπ ⁻¹' (V : Set Y))ᶜ :=
    coe_support_vanishingIdeal _
  have hdense : IsNowhereDense (W.support : Set D.blowUp) := by
    rw [hW]
    exact nowhereDense_boundary_blowUp D hV hDV
  have seq : ∃ S : Scheme.BlowUpSequence D.blowUp,
      (∀ i : Fin S.length, AlgebraicGeometry.IsRegular (S.center i).subscheme) ∧
      AlgebraicGeometry.IsRegular S.last ∧
      (∀ i : Fin S.length, ∀ x ∈ (S.center i).support,
        S.stageMap i.castSucc x ∈ W.support) ∧
      (W.comap S.composite).radical.IsInvertible ∧
      (W.comap S.composite).radical.IsSncBoundary :=
    principalize X' W hdense
  obtain ⟨S,_,hreg',hmiss,_,hsnc⟩ := seq
  obtain ⟨K,hK,u,hu,_⟩ := exists_blowUp_composite_iso S
  obtain ⟨J,hJ,w,hw,_⟩ := blowUp.exists_comp_iso D K
  have hJV : ∀ y ∈ V, y ∉ J.support := by
    intro y hy hym
    change y ∈ (J.support : Set Y) at hym
    rw [hJ, hK] at hym
    rcases hym with hd | ⟨z,hz,rfl⟩
    · exact hDV y hy hd
    · obtain ⟨i,t,ht,rfl⟩ := Set.mem_iUnion.mp hz
      have ha := hmiss i t ht
      change S.stageMap i.castSucc t ∈ (W.support : Set D.blowUp) at ha
      rw [hW] at ha
      exact ha hy
  let e := u.trans w
  have he : e.hom ≫ J.blowUpπ = S.composite ≫ D.blowUpπ := by
    rw [show e.hom = u.hom ≫ w.hom from rfl, Category.assoc, hw, ← Category.assoc, hu]
  have he' : e.inv ≫ S.composite ≫ D.blowUpπ = J.blowUpπ := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hproper : IsProper J.blowUpπ := blowUp.isProper_π J
  have hs : Smooth (e.hom ≫ J.blowUpπ ≫ π) :=
    (Scheme.smooth_iff_isRegular _).mpr hreg'
  have hs' : Smooth (J.blowUpπ ≫ π) := by
    have hs'' : Smooth (e.inv ≫ e.hom ≫ J.blowUpπ ≫ π) := by infer_instance
    rwa [Iso.inv_hom_id_assoc] at hs''
  have hirr : IrreducibleSpace J.blowUp := (irreducible_blowUp J hV hJV).1
  obtain ⟨m,hm⟩ := exists_smoothOfRelativeDimension_of_preconnectedSpace (J.blowUpπ ≫ π)
  refine ⟨J,hJV,((W.comap S.composite).radical).comap e.inv,m,?_,
    boundary_of_open_immersion e.inv _ hsnc,hm⟩
  intro z
  rw [support_comap, support_radical, support_comap]
  change S.composite (e.inv z) ∈ (W.support : Set D.blowUp) ↔ _
  rw [hW]
  change D.blowUpπ (S.composite (e.inv z)) ∉ V ↔ _
  have hez : D.blowUpπ (S.composite (e.inv z)) = J.blowUpπ z :=
    congrArg (fun p => p z) he'
  rw [hez]

end ResolutionCharts
end
