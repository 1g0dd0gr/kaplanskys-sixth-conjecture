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
public import LeanK6.Rigidity.ResolutionOfPairs.AtlasCover
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.SchemeOpen
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Compatible affine charts on the resolved model

For an affine smooth integral variety over an algebraically closed field of
characteristic zero, start with a finite tuple of affine generators including
the unit. A second tuple generates the unit ideal. The closure of the Segre
map of the two tuples has smooth affine charts, with normal crossings on the
complement of the given affine variety. These charts cover and share one
point valued in the function field of the original variety.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial ProjectiveImage

variable {I k A : Type} [Fintype I] [Field k] [IsAlgClosed k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A]

/-- The explicit affine construction, with the geometric resolution theorem as input. -/
theorem affine_model_and_atlas_of_resolution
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
        Nonempty (ProjectiveAtlas (IsScalarTower.toAlgHom k A (FractionRing A))
          (productFamily f g) (fun t => X (o,t.2)) π j E) := by
  have : Algebra.FiniteType k A := Algebra.FiniteType.of_finitePresentation
  let K := FractionRing A
  let q := IsScalarTower.toAlgHom k A K
  have hq : Function.Injective q := IsFractionRing.injective A K
  let v : I → K := fun i => q (f i)
  have ho1 : v o = 1 := by rw [show v o = q (f o) from rfl, ho, map_one]
  have hv : v o ≠ 0 := ho1.trans_ne one_ne_zero
  obtain ⟨M,hcov⟩ := model_exists_with_cover k v hv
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
  obtain ⟨i,hoi,hfield,himage,hγ⟩ :=
    open_of_chart_equiv_generic M.point M.base M.over_base q hq (M.charts.U o).property
      (M.charts.mem o hv) e he
  obtain ⟨hp',_,j,hoj,hdj,hji,hcompl⟩ :=
    open_into_resolved_model M.base (M.charts.U o).val hne i himage J hJ E m hboundary
  have hbase : j ≫ J.blowUpπ ≫ M.base = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← Category.assoc, hji, hfield]
  have hγ' : (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j) ≫ J.blowUpπ = M.point := by
    rw [Category.assoc, hji, hγ]
  obtain ⟨n,g,hg,hcharts⟩ := atlas_of_resolved_image v M hv ho1 q hq f
    (fun _ => rfl) hcov e he J hJ E hboundary j hγ'
  exact ⟨J.blowUp, J.blowUpπ ≫ M.base, j, E, n, m, g, hp', hdim, hoj, hdj, hbase,
    hsnc, hcompl, hg, hcharts⟩

end ResolutionCharts
end
