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

public import LeanK6.Rigidity.ResolutionOfPairs.CoveredModel
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveEmbedding

@[expose] public section

/-!
# The projective image of a generic tuple

The integral closed image of a field-valued point is projective and
covered by its nonempty standard affine charts. A polynomial quotient
embedded in the field by evaluation at the normalized coordinates of
one of these charts is its coordinate ring.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
variable (k) (v : I → K)

theorem projective_model [Finite I] {o : I} (ho : v o ≠ 0) :
    ∃ M : Model k v, HasProjectiveEmbedding M.base ∧
      ∀ y : M.space, ∃ i : I, v i ≠ 0 ∧ y ∈ (M.charts.U i).val := by
  let M : Model k v :=
    ⟨space k v ho, base k v ho, (projectivePoint k v ho).toImage,
      proper k v ho, integral k v ho, over_base k v ho, (ambient k v ho).onImage,
      (ambient k v ho).injective⟩
  refine ⟨M,⟨I,inferInstance,(projectivePoint k v ho).imageι,inferInstance,rfl⟩,fun y => ?_⟩
  obtain ⟨i,hi⟩ := standardOpen_cover k ((projectivePoint k v ho).imageι y)
  have hm : y ∈ (M.charts.U i).val := hi
  exact ⟨i,active_of_mem k v M hm ho,hm⟩

variable {k v}

set_option backward.isDefEq.respectTransparency false in
theorem standard_chart_of_quotient (M : Model k v) (i : I) (hi : v i ≠ 0)
    (H : Ideal (MvPolynomial I k)) (ξ : (MvPolynomial I k ⧸ H) →+* K)
    (hinj : Function.Injective ξ)
    (hξ : ∀ p, ξ (Ideal.Quotient.mk H p) = aeval (fun l => v l / v i) p) :
    let Q := MvPolynomial I k ⧸ H
    ∃ ι : Spec (CommRingCat.of Q) ⟶ M.space, IsOpenImmersion ι ∧
      ι ≫ M.base = Spec.map (CommRingCat.ofHom (algebraMap k Q)) ∧
      Set.range ι = ((M.charts.U i).val : Set M.space) ∧
      Spec.map (CommRingCat.ofHom ξ) ≫ ι = M.point := by
  let Q := MvPolynomial I k ⧸ H
  let η : Q →ₐ[k] K := { ξ with
    commutes' := fun c => (hξ (C c)).trans (aeval_C _ c) }
  let ψ := Ideal.Quotient.mkₐ k H
  let f : I → Q := ψ ∘ X
  have hf (l : I) : η (f l) = v l / v i := (hξ (X l)).trans (aeval_X _ l)
  have hgen : Algebra.adjoin k (Set.range f) = ⊤ := by
    rw [show f = ψ ∘ X from rfl,Algebra.adjoin_range_eq_range_aeval,
      ← MvPolynomial.aeval_unique ψ]
    exact (AlgHom.range_eq_top ψ).mpr Ideal.Quotient.mk_surjective
  obtain ⟨e,he⟩ := equiv_of_generators (M.evaluation hi) η (M.evaluation_injective hi) hinj
    f hgen (fun l => ⟨M.charts.ratio i l,(M.evaluation_coordinate hi l).trans (hf l).symm⟩)
    (M.exists_constant hi) (by
      rw [show (fun l => η (f l)) = fun l => v l / v i from funext hf]
      exact M.evaluation_exists_poly hi)
  exact open_of_chart_equiv_generic M.point M.base M.over_base η hinj (M.charts.U i).property
    (M.charts.mem i hi) e he

end ResolutionCharts.ProjectiveImage
end
