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

public import Hironaka.Algebra.RegularSmooth.SchemeForms
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.RegularCharts
public import LeanK6.Rigidity.ResolutionOfPairs.StalkBoundary

@[expose] public section

/-!
# Polynomial normal crossings on an affine chart of a smooth scheme

The uniform dimension of the smooth scheme supplies the same number of
parameters at every closed point of every chart. No global choice of
components of the divisor is needed.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

variable {k I B : Type} [Field k] [PerfectField k] [CommRing B] {Y : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem closed_dimension (m : ℕ)
    (f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension m f] (x : PrimeSpectrum B)
    (hx : IsClosed ({x} : Set (PrimeSpectrum B))) :
    IsRegularLocalRing (Localization.AtPrime x.asIdeal) ∧
    ringKrullDim (Localization.AtPrime x.asIdeal) = m := by
  let e := (Spec.stalkIso (CommRingCat.of B) x).commRingCatIsoToRingEquiv
  have hf : Smooth f := SmoothOfRelativeDimension.smooth m f
  have hsm : x ∈ f.smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr hf]
    trivial
  have hreg : IsRegularLocalRing ((Spec (CommRingCat.of B)).presheaf.stalk x) :=
    Scheme.isRegularAt_of_mem_smoothLocus f hsm
  exact ⟨IsRegularLocalRing.of_ringEquiv e,
    (ringKrullDim_eq_of_ringEquiv e).symm.trans
      (Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed f m hx)⟩

theorem polynomialSNCAt_of_smooth_chart [Fintype I]
    (m : ℕ) (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension m π]
    (j : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j]
    (E : Y.IdealSheafData) (hE : E.IsSncBoundary)
    (φ : MvPolynomial I k →+* B) (hφ : Function.Surjective φ)
    (a : MvPolynomial I k)
    (ha : ((E.comap j).support : Set (Spec (CommRingCat.of B)))ᶜ =
      (PrimeSpectrum.basicOpen (φ a) : Set (PrimeSpectrum B)))
    (x : I → k) (hx : x ∈ zeroLocus k (RingHom.ker φ)) :
    PolynomialSNCAt (RingHom.ker φ) a m x := by
  refine polynomialSNCAt_of_parameters φ hφ a ?_ x hx
  intro q hq
  have : SmoothOfRelativeDimension m (j ≫ π) := by
    rw [← Nat.zero_add m]
    infer_instance
  obtain ⟨hreg,hdim⟩ := closed_dimension m (j ≫ π) q hq
  exact ⟨hreg,hdim,boundary_parameters j E hE _ ha q hdim⟩

end ResolutionCharts
end

/-!
# A polynomial presentation of a chart of the resolved model

The structure map of a blowup chart identifies the pullback of the
distinguished section. The scheme-theoretic normal-crossing equations
induce the corresponding local equations in polynomial coordinates.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

variable {k I : Type} [Field k] [PerfectField k] [Fintype I] {Y : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem polynomialSNCAt_of_resolved_chart
    (m : ℕ) (π : Y ⟶ Spec (CommRingCat.of k)) (V : Y.Opens)
    (J : Y.IdealSheafData) [SmoothOfRelativeDimension m (J.blowUpπ ≫ π)]
    (E : J.blowUp.IdealSheafData) (hE : E.IsSncBoundary)
    (hs : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V)
    (U : Y.affineOpens) (r : Γ(Y,U)) (hr : Y.basicOpen r = V ⊓ U.val)
    (b : Γ(Y,U)) (hb : b ∈ J.ideal U)
    (φ : MvPolynomial I k →+* centerChart (J.ideal U) b)
    (hφ : Function.Surjective φ) (a : MvPolynomial I k)
    (ha : φ a = algebraMap Γ(Y,U) (centerChart (J.ideal U) b) r)
    (x : I → k) (hx : x ∈ zeroLocus k (RingHom.ker φ)) :
    PolynomialSNCAt (RingHom.ker φ) a m x := by
  let B := ↥(centerChart (J.ideal U) b)
  let j : Spec (CommRingCat.of B) ⟶ J.blowUp := blowUp.chart J U ⟨b,hb⟩
  have : IsOpenImmersion j := blowUp.isOpenImmersion_chart J U ⟨b,hb⟩
  refine polynomialSNCAt_of_smooth_chart m (J.blowUpπ ≫ π) j E hE φ hφ a ?_ x hx
  rw [ha]
  exact chart_support_compl J.blowUpπ j V E hs U (algebraMap Γ(Y,U) B)
    (blowUp.chart_π J U ⟨b,hb⟩) r hr

end ResolutionCharts
end
