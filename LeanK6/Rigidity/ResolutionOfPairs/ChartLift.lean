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

public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import LeanK6.Rigidity.ResolutionOfPairs.CoveredModel
public import LeanK6.Rigidity.ResolutionOfPairs.GenericChart
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.QuotientChart
public import LeanK6.Rigidity.ResolutionOfPairs.SchemeOpen

@[expose] public section

/-!
# Lifting a fixed generic point through every affine chart

On a blowup chart, restriction of the generic evaluation to its base
chart agrees with the chosen point of the projective image. Both lifts
therefore agree by the isomorphism off the center. The presentation
identifies the image, the boundary, and the map to the base field.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (q : A →ₐ[k] K)
    (hq : Function.Injective q) (f : I → A) (hv : ∀ i, v i = q (f i))
    (J : M.space.IdealSheafData)
    (hJ : ∀ y ∈ (M.charts.U o).val, y ∉ J.support)
    (E : J.blowUp.IdealSheafData)
    (hs : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ (M.charts.U o).val)
    (γ : Spec (CommRingCat.of K) ⟶ J.blowUp) (hγ : γ ≫ J.blowUpπ = M.point)

include ho hq hv hJ hs hγ in
set_option backward.isDefEq.respectTransparency false in
theorem lift_chart {B : Type} (g : B → A) (i : I) (j : B)
    (hi : v i ≠ 0) (hj : q (g j) ≠ 0)
    (b : B → Γ(M.space,M.charts.U i))
    (hb : Ideal.span (Set.range b) = J.ideal (M.charts.U i))
    (hbj : b j ∈ J.ideal (M.charts.U i))
    (d : ℕ) (hscale : ∀ l, v i ^ d * M.evaluation hi (b l) = q (g l)) :
    let H := chartIdeal k (productFamily f g) (i,j)
    let Q := MvPolynomial (I × B) k ⧸ H
    ∃ (ι : Spec (CommRingCat.of Q) ⟶ J.blowUp) (ξ : Q →+* K),
      IsOpenImmersion ι ∧
      ι ≫ J.blowUpπ ≫ M.base = Spec.map (CommRingCat.ofHom (algebraMap k Q)) ∧
      (∀ t : PrimeSpectrum Q, ι t ∉ E.support ↔ Ideal.Quotient.mk H (X (o,j)) ∉ t.asIdeal) ∧
      Function.Injective ξ ∧
      (∀ p, ξ (Ideal.Quotient.mk H p) = aeval (normalized (productFamily f g) (i,j) q) p) ∧
      Spec.map (CommRingCat.ofHom ξ) ≫ ι = γ ∧
      Set.range ι = Set.range (blowUp.chart J (M.charts.U i) ⟨b j,hbj⟩) := by
  let U := M.charts.U i
  let T := ↥(centerChart (J.ideal U) (b j))
  let s : Spec (CommRingCat.of T) ⟶ J.blowUp := blowUp.chart J U ⟨b j,hbj⟩
  have : IsOpenImmersion s := blowUp.isOpenImmersion_chart J U ⟨b j,hbj⟩
  have hπ : s ≫ J.blowUpπ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(M.space,U) T)) ≫ U.property.fromSpec :=
    blowUp.chart_π J U ⟨b j,hbj⟩
  obtain ⟨φ,e,hφ,hker,hrow,hcoeff,he,heR,heφ⟩ :=
    presentation_generic v M q hq f hv o g i j hi hj J b hb d hscale
  have heγ : Spec.map (CommRingCat.ofHom e) ≫ s = γ := by
    have : IsIso (J.blowUpπ ∣_ J.support.compl) :=
      blowUp.isIso_π_restrict_compl_support J
    refine equal_of_restrict_iso J.blowUpπ J.support.compl _ _ ?_ ?_
    · have he' : e.comp (algebraMap Γ(M.space,U) T) = M.evaluation hi := RingHom.ext heR
      rw [Category.assoc, hπ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        he', hγ]
      exact pointEval_spec M.point (M.charts.mem i hi) U.property
    · rw [hγ]
      rintro _ ⟨x,rfl⟩
      exact hJ _ (M.charts.mem o ho (Set.mem_univ x))
  refine quotient_chart_of_presentation (J.blowUpπ ≫ M.base) E γ s e he heγ
    _ (X (o,j)) _ φ hφ hker ?_ ?_ heφ
  · have hc : Spec.preimage (U.property.fromSpec ≫ M.base) ≫
        CommRingCat.ofHom (algebraMap Γ(M.space,U) T) = CommRingCat.ofHom (φ.comp C) := by
      ext c
      exact congrArg Subtype.val (hcoeff c).symm
    rw [← Category.assoc, hπ, Category.assoc,
      ← Spec.map_preimage (U.property.fromSpec ≫ M.base), ← Spec.map_comp, hc]
  · rw [hrow]
    exact chart_support_compl J.blowUpπ s (M.charts.U o).val E hs U
      (algebraMap Γ(M.space,U) T) hπ (M.charts.ratio i o) (M.charts.domain i o)

end ResolutionCharts.ProjectiveImage
end
