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

public import Hironaka.Resolution.Algebraic.Hir64.ComponentwiseCorollaries
public import Hironaka.Resolution.Algebraic.Hir64.MainTheoremI
public import LeanK6.Rigidity.ResolutionOfPairs.RelativeResolution
public import LeanK6.Rigidity.ResolutionOfPairs.ResolutionCharts
public import LeanK6.Rigidity.ResolutionOfPairs.SmoothDomain

@[expose] public section

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]

theorem exists_resolution_center (V : Y.Opens) (hV : (V : Set Y).Nonempty)
    (hsm : V ≤ π.smoothLocus) :
    ∃ J : Y.IdealSheafData, (∀ y ∈ V, y ∉ J.support) ∧
      ∃ (E : J.blowUp.IdealSheafData) (m : ℕ),
        (∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ V) ∧
        E.IsSncBoundary ∧ SmoothOfRelativeDimension m (J.blowUpπ ≫ π) := by
  refine exists_resolution_center_of_hironaka π ?_ ?_ V hV hsm
  · intro X _
    exact exists_support_eq_singularLocus_isRegular_blowUp X
  · intro X hX W hW
    exact @exists_blowUpSequence_isInvertible_isSncBoundary_radical_comap k _ _ X hX W hW

end ResolutionCharts
end

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial ProjectiveImage

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I k A : Type} [Fintype I] [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A]

theorem affine_compactification (f : I → A) (o : I) (ho : f o = 1)
    (hgen : Algebra.adjoin k (Set.range f) = ⊤) :
    ∃ (n m : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ (i : I) (j : Fin n) (x : I × Fin n → k),
        x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j)) →
          PolynomialSNCAt (chartIdeal k (productFamily f g) (i,j)) (X (o,j)) m x :=
  affine_compactification_of_resolution (fun {_} _ π _ => exists_resolution_center π) f o ho hgen

/-- The smooth compactification and normal-crossing boundary as schemes over the field. -/
theorem scheme_compactification (k A : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] [IsDomain A] :
    ∃ (Z : Scheme.{0}) (π : Z ⟶ Spec (CommRingCat.of k))
      (j : Spec (CommRingCat.of A) ⟶ Z) (E : Z.IdealSheafData),
      IsProper π ∧ Smooth π ∧ IsOpenImmersion j ∧ DenseRange j ∧
        j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
        E.IsSncBoundary ∧ (E.support : Set Z) = (Set.range j)ᶜ :=
  scheme_compactification_of_resolution k A (fun {_} _ π _ => exists_resolution_center π)

end ResolutionCharts
end
