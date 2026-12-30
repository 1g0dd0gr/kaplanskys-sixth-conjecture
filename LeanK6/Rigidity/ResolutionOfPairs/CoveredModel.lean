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

public import LeanK6.Rigidity.ResolutionOfPairs.CompactOpen
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveModel

@[expose] public section

/-!
# The covering by active coordinate charts and the common generic point

Each nonempty standard open of the projective image contains the chosen
point over the function field. The identification of the original affine
open sends its generic point to that point. This identity is preserved
when both maps lift across a modification away from the affine open.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I k A K : Type} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A]

theorem standardOpen_cover (k : Type) [Field k] (x : Proj (grading I k)) :
    ∃ i : I, x ∈ (standardOpen k i).val := by
  have hgen : Algebra.adjoin (grading I k 0) (Set.range (X : I → MvPolynomial I k)) = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => exact (Algebra.adjoin _ _).algebraMap_mem (constants I k c)
    | add _ _ h h' => exact add_mem h h'
    | mul_X _ i h => exact mul_mem h (Algebra.subset_adjoin (Set.mem_range_self i))
  exact TopologicalSpace.Opens.mem_iSup.mp
    ((Proj.iSup_basicOpen_eq_top' (grading I k) X (fun i => ⟨1,X_mem k i⟩) hgen).ge
      (Set.mem_univ x))

namespace ProjectiveImage

variable (k) (v : I → K) {o : I} (ho : v o ≠ 0)

theorem active_of_mem (M : Model k v) {i : I} {y : M.space}
    (hy : y ∈ (M.charts.U i).val) (ho : v o ≠ 0) : v i ≠ 0 := by
  have : IsIntegral M.space := M.integral
  let x : PrimeSpectrum K := ⟨⊥,inferInstance⟩
  obtain ⟨z,hz⟩ := nonempty_preirreducible_inter
    (M.charts.U i).val.isOpen (M.charts.U o).val.isOpen ⟨y,hy⟩
    ⟨M.point x, M.charts.mem o ho (Set.mem_univ x)⟩
  intro hi
  have h : M.charts.ratio o i = 0 := by
    apply M.evaluation_injective ho
    rw [M.evaluation_coordinate, hi, zero_div, map_zero]
  have hz' : z ∈ M.space.basicOpen (M.charts.ratio o i) := by
    rw [M.charts.domain]
    exact hz
  rw [h, Scheme.basicOpen_zero] at hz'
  exact hz'

theorem model_exists_with_cover [Finite I] (ho : v o ≠ 0) :
    ∃ M : Model k v, ∀ y : M.space, ∃ i : I, v i ≠ 0 ∧ y ∈ (M.charts.U i).val := by
  let M : Model k v :=
    ⟨space k v ho, base k v ho, (projectivePoint k v ho).toImage,
      proper k v ho, integral k v ho, over_base k v ho, (ambient k v ho).onImage,
      (ambient k v ho).injective⟩
  refine ⟨M, fun y => ?_⟩
  obtain ⟨i,hi⟩ := standardOpen_cover k ((projectivePoint k v ho).imageι y)
  have hm : y ∈ (M.charts.U i).val := hi
  exact ⟨i,active_of_mem k v M hm ho,hm⟩

end ProjectiveImage

variable {X Y Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem equal_of_restrict_iso (f : Z ⟶ Y) (W : Y.Opens) [IsIso (f ∣_ W)]
    (p q : X ⟶ Z) (h : p ≫ f = q ≫ f) (hq : Set.range (q ≫ f) ⊆ (W : Set Y)) :
    p = q := by
  let U := f ⁻¹ᵁ W
  have hq' : Set.range q ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hq ⟨x,rfl⟩
  have hp' : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hq ⟨x,congrArg (fun g => g x) h.symm⟩
  let p' := IsOpenImmersion.lift U.ι p hp'
  let q' := IsOpenImmersion.lift U.ι q hq'
  have hp : p' ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have hq : q' ≫ U.ι = q := IsOpenImmersion.lift_fac _ _ _
  have he : p' = q' := by
    apply (cancel_mono (f ∣_ W)).mp
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      ← Category.assoc, hp, hq, h]
  rw [← hp, ← hq, he]

set_option backward.isDefEq.respectTransparency false in
theorem open_of_chart_equiv_generic
    (γ : Spec (CommRingCat.of K) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
    (hγ : γ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (q : A →ₐ[k] K) (hq : Function.Injective q)
    {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ γ ⁻¹ᵁ U)
    (e : Γ(Y,U) ≃+* A) (he : ∀ r, q (e r) = pointEval γ U h r) :
    ∃ i : Spec (CommRingCat.of A) ⟶ Y, IsOpenImmersion i ∧
      i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧ Set.range i = (U : Set Y) ∧
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ i = γ := by
  let ψ : Γ(Y,U) ⟶ CommRingCat.of A := CommRingCat.ofHom e.toRingHom
  have hψ : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr e.bijective
  have hspec : Spec.preimage (hU.fromSpec ≫ π) ≫ ψ =
      CommRingCat.ofHom (algebraMap k A) := by
    ext a
    change e ((Spec.preimage (hU.fromSpec ≫ π)).hom a) = algebraMap k A a
    apply hq
    rw [he, q.commutes]
    exact RingHom.congr_fun (pointEval_over_base γ h hU π hγ) a
  refine ⟨Spec.map ψ ≫ hU.fromSpec,inferInstance,?_,?_,?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ π), ← Spec.map_comp, hspec]
  · change Set.range (hU.fromSpec ∘ Spec.map ψ) = _
    have hu : Function.Surjective (Spec.map ψ) := (Spec.map ψ).homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hu,
      Set.image_univ, hU.range_fromSpec]
  · have hqψ : ψ ≫ CommRingCat.ofHom q.toRingHom =
        CommRingCat.ofHom (pointEval γ U h) := by
      ext r
      exact he r
    rw [← Category.assoc, ← Spec.map_comp, hqψ, pointEval_spec]

end ResolutionCharts
end
