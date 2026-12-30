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

public import LeanK6.Rigidity.ResolutionOfPairs.ResolvedCharts

@[expose] public section

/-!
# The scheme behind each polynomial chart

The quotient presentation of the coordinate ring determines an affine open
of the same resolved scheme that contains the given affine variety. The
map is over the base field and the nonvanishing of the distinguished
coordinate is precisely the complement of the pulled-back boundary.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

variable {k I : Type} [Field k] {Y Z : Scheme.{0}}

/-- A presentation of an affine open of `Z`, including the equation of
the complement of the embedded affine variety in this open. -/
def IsPresentedChart (π : Z ⟶ Spec (CommRingCat.of k)) (E : Z.IdealSheafData)
    (H : Ideal (MvPolynomial I k)) (a : MvPolynomial I k) : Prop :=
  ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ Z) (φ : MvPolynomial I k →+* B),
    IsOpenImmersion j ∧ Function.Surjective φ ∧ RingHom.ker φ = H ∧
    j ≫ π = Spec.map (CommRingCat.ofHom (φ.comp C)) ∧
    ((E.comap j).support : Set (Spec B))ᶜ =
      (PrimeSpectrum.basicOpen (φ a) : Set (PrimeSpectrum B))

theorem IsPresentedChart.polynomialSNCAt [PerfectField k] [Fintype I]
    {π : Z ⟶ Spec (CommRingCat.of k)} {E : Z.IdealSheafData}
    {H : Ideal (MvPolynomial I k)} {a : MvPolynomial I k}
    (hc : IsPresentedChart π E H a) (m : ℕ) [SmoothOfRelativeDimension m π]
    (hE : E.IsSncBoundary) (x : I → k) (hx : x ∈ zeroLocus k H) :
    PolynomialSNCAt H a m x := by
  obtain ⟨B,j,φ,hj,hφ,hker,_,ha⟩ := hc
  rw [← hker] at hx ⊢
  exact polynomialSNCAt_of_smooth_chart m π j E hE φ hφ a ha x hx

set_option backward.isDefEq.respectTransparency false in
theorem presentedChart_of_resolved_chart
    (π : Y ⟶ Spec (CommRingCat.of k)) (V : Y.Opens)
    (J : Y.IdealSheafData) (E : J.blowUp.IdealSheafData)
    (hs : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V)
    (U : Y.affineOpens) (r : Γ(Y,U)) (hr : Y.basicOpen r = V ⊓ U.val)
    (b : Γ(Y,U)) (hb : b ∈ J.ideal U)
    (φ : MvPolynomial I k →+* centerChart (J.ideal U) b)
    (hφ : Function.Surjective φ) (a : MvPolynomial I k)
    (ha : φ a = algebraMap Γ(Y,U) (centerChart (J.ideal U) b) r)
    (hbase : ∀ c : k, φ (C c) = algebraMap Γ(Y,U) (centerChart (J.ideal U) b)
      ((Spec.preimage (U.property.fromSpec ≫ π)).hom c)) :
    IsPresentedChart (J.blowUpπ ≫ π) E (RingHom.ker φ) a := by
  let B := ↥(centerChart (J.ideal U) b)
  let ι : Spec (CommRingCat.of B) ⟶ J.blowUp := blowUp.chart J U ⟨b,hb⟩
  have hι : IsOpenImmersion ι := blowUp.isOpenImmersion_chart J U ⟨b,hb⟩
  have hιπ : ι ≫ J.blowUpπ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Y,U) B)) ≫ U.property.fromSpec :=
    blowUp.chart_π J U ⟨b,hb⟩
  refine ⟨CommRingCat.of B,ι,φ,hι,hφ,rfl,?_,?_⟩
  · have he : Spec.preimage (U.property.fromSpec ≫ π) ≫
        CommRingCat.ofHom (algebraMap Γ(Y,U) B) = CommRingCat.ofHom (φ.comp C) := by
      ext c
      exact congrArg Subtype.val (hbase c).symm
    rw [← Category.assoc, hιπ, Category.assoc,
      ← Spec.map_preimage (U.property.fromSpec ≫ π), ← Spec.map_comp, he]
  · rw [ha]
    exact chart_support_compl J.blowUpπ ι V E hs U (algebraMap Γ(Y,U) B) hιπ r hr

end ResolutionCharts
end
