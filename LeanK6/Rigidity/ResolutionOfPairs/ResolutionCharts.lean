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

public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveModel
public import LeanK6.Rigidity.ResolutionOfPairs.SchemeCharts
public import LeanK6.Rigidity.ResolutionOfPairs.SchemeOpen
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Simultaneous polynomial normal-crossing charts

A single tuple of regular functions on the original affine variety describes
all the charts of the resolved projective image. The powers used to move
between standard affine opens cancel from the ratios on each blowup chart.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [IsAlgClosed k] [PerfectField k] [Algebra.FiniteType k A] [IsDomain A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (ho1 : v o = 1) (q : A →ₐ[k] K)
    (hq : Function.Injective q) (f : I → A) (hv : ∀ i, v i = q (f i))

include hq hv ho1 in
theorem equations_of_resolved_image [Fintype I] [IsLocallyNoetherian (M.space)]
    (e : Γ(M.space, M.charts.U o) ≃+* A)
    (he : ∀ r, q (e r) = M.evaluation ho r)
    (J : (M.space).IdealSheafData)
    (hJ : ∀ y ∈ (M.charts.U o).val, y ∉ J.support)
    (m : ℕ) [SmoothOfRelativeDimension m (J.blowUpπ ≫ M.base)]
    (E : J.blowUp.IdealSheafData) (hE : E.IsSncBoundary)
    (hs : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ (M.charts.U o).val) :
    ∃ (n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ (i : I) (j : Fin n) (x : I × Fin n → k),
        x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j)) →
          IsPresentedChart (J.blowUpπ ≫ M.base) E
            (chartIdeal k (productFamily f g) (i,j)) (X (o,j)) ∧
          PolynomialSNCAt (chartIdeal k (productFamily f g) (i,j)) (X (o,j)) m x := by
  obtain ⟨n,g,hg,hlocal⟩ := presentations_of_center v M ho ho1 q hq f hv e he J hJ
  refine ⟨n,g,hg,?_⟩
  intro i j x hx
  obtain ⟨b,hb,φ,hφ,hker,hrow,hbase⟩ := hlocal i j x hx
  rw [← hker] at hx ⊢
  have hc := presentedChart_of_resolved_chart M.base (M.charts.U o).val J E hs
    (M.charts.U i) (M.charts.ratio i o) (M.charts.domain i o)
    b hb φ hφ (X (o,j)) hrow hbase
  exact ⟨hc,hc.polynomialSNCAt m hE x hx⟩

end ResolutionCharts.ProjectiveImage
end

/-!
# Smooth compactification with simple normal-crossing boundary

For an affine smooth integral variety over an algebraically closed field of
characteristic zero, start with a finite tuple of affine generators including
the unit. A second tuple generates the unit ideal. The closure of the Segre
map of the two tuples has smooth affine charts, with normal crossings on the
complement of the given affine variety.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial ProjectiveImage

variable {I k A : Type} [Fintype I] [Field k] [IsAlgClosed k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A]

/-- The explicit affine construction, with the geometric resolution theorem as input. -/
theorem affine_model_and_charts_of_resolution
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of k))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (f : I → A) (o : I) (ho : f o = 1)
    (hgen : Algebra.adjoin k (Set.range f) = ⊤) :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ Spec (CommRingCat.of k))
      (j : Spec (CommRingCat.of A) ⟶ Z) (E : Z.IdealSheafData)
      (n m : ℕ) (g : Fin n → A),
      IsProper π ∧ SmoothOfRelativeDimension m π ∧ IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
        E.IsSncBoundary ∧ (E.support : Set Z) = (Set.range j)ᶜ ∧
        Ideal.span (Set.range g) = ⊤ ∧
        ∀ (i : I) (l : Fin n) (x : I × Fin n → k),
          x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,l)) →
          IsPresentedChart π E (chartIdeal k (productFamily f g) (i,l)) (X (o,l)) ∧
          PolynomialSNCAt (chartIdeal k (productFamily f g) (i,l)) (X (o,l)) m x := by
  have : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  let K := FractionRing A
  let q := IsScalarTower.toAlgHom k A K
  have hq : Function.Injective q := IsFractionRing.injective A K
  let v : I → K := fun i => q (f i)
  have ho1 : v o = 1 := by rw [show v o = q (f o) from rfl, ho, map_one]
  have hv : v o ≠ 0 := ho1.trans_ne one_ne_zero
  obtain ⟨M⟩ := model_exists k v hv
  have hp : IsProper M.base := M.proper
  have hn : IsLocallyNoetherian (M.space) :=
    LocallyOfFiniteType.isLocallyNoetherian (M.base)
  have hi : IsIntegral (M.space) := M.integral
  obtain ⟨e,he⟩ := origin_equiv v M hv ho1 q hq f (fun _ => rfl) hgen
  have hs := origin_smooth v M hv q hq e he
  have hsm := le_smoothLocus_of_chart (M.charts.U o).property (M.base) hs
  have hne : ((M.charts.U o).val : Set (M.space)).Nonempty := by
    let x : PrimeSpectrum K := ⟨⊥,inferInstance⟩
    exact ⟨M.point x, M.charts.mem o hv (Set.mem_univ x)⟩
  obtain ⟨J,hJ,E,m,hboundary,hsnc,hdim⟩ :=
    resolve (M.base) (M.charts.U o).val hne hsm
  obtain ⟨i,hoi,hfield,himage⟩ :=
    open_of_chart_equiv M.point M.base M.over_base q hq (M.charts.U o).property
      (M.charts.mem o hv) e he
  obtain ⟨hp',_,j,hoj,hdj,hji,hcompl⟩ :=
    open_into_resolved_model M.base (M.charts.U o).val hne i himage J hJ E m hboundary
  have hbase : j ≫ J.blowUpπ ≫ M.base = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← Category.assoc, hji, hfield]
  obtain ⟨n,g,hg,hcharts⟩ := equations_of_resolved_image v M hv ho1 q hq f
    (fun _ => rfl) e he J hJ m E hsnc hboundary
  exact ⟨J.blowUp, J.blowUpπ ≫ M.base, j, E, n, m, g, hp', hdim, hoj, hdj, hbase,
    hsnc, hcompl, hg, hcharts⟩

/-- Polynomial charts for the complex-analytic inverse function argument. -/
theorem affine_compactification_of_resolution
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of k))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π))
    (f : I → A) (o : I) (ho : f o = 1)
    (hgen : Algebra.adjoin k (Set.range f) = ⊤) :
    ∃ (n m : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ (i : I) (j : Fin n) (x : I × Fin n → k),
        x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j)) →
          PolynomialSNCAt (chartIdeal k (productFamily f g) (i,j)) (X (o,j)) m x := by
  obtain ⟨_,_,_,_,n,m,g,_,_,_,_,_,_,_,hg,hc⟩ :=
    affine_model_and_charts_of_resolution resolve f o ho hgen
  exact ⟨n,m,g,hg,fun i l x hx => (hc i l x hx).2⟩

/-- The smooth compactification and normal-crossing boundary as schemes over the field. -/
theorem scheme_compactification_of_resolution (k A : Type) [Field k] [IsAlgClosed k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A]
    (resolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of k))
      [IsProper π] (V : Y.Opens), (V : Set Y).Nonempty → V ≤ π.smoothLocus →
        ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
          ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
            (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
            E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π)) :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ Spec (CommRingCat.of k))
      (j : Spec (CommRingCat.of A) ⟶ Z) (E : Z.IdealSheafData),
      IsProper π ∧ Smooth π ∧ IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
        E.IsSncBoundary ∧ (E.support : Set Z) = (Set.range j)ᶜ := by
  have : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let f : Option (Fin n) → A := fun i => i.elim 1 (φ ∘ MvPolynomial.X)
  have hgen : Algebra.adjoin k (Set.range f) = ⊤ := by
    have hg : Algebra.adjoin k (Set.range (φ ∘ MvPolynomial.X)) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval, ← MvPolynomial.aeval_unique φ]
      exact (AlgHom.range_eq_top φ).mpr hφ
    apply top_unique
    rw [← hg]
    apply Algebra.adjoin_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  obtain ⟨Z,π,j,E,_,m,_,hp,hdim,hoj,hdj,hbase,hsnc,hcompl,_⟩ :=
    affine_model_and_charts_of_resolution resolve f none rfl hgen
  exact ⟨Z,π,j,E,hp,SmoothOfRelativeDimension.smooth m π,hoj,hdj,hbase,hsnc,hcompl⟩

end ResolutionCharts
end
