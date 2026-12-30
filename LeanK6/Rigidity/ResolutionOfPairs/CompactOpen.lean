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

public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveCharts

@[expose] public section

/-!
# The affine open as a scheme over the ground field

The chart ring equivalence gives an open immersion of the affine variety
over the field. If a modification is an isomorphism over a larger open, the
immersion lifts and its image is precisely the inverse image of the chart.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

variable {X Y Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem lift_open_of_restrict_iso (f : Z ⟶ Y) (W : Y.Opens) [IsIso (f ∣_ W)]
    (i : X ⟶ Y) [IsOpenImmersion i] (hi : Set.range i ⊆ (W : Set Y)) :
    ∃ j : X ⟶ Z, IsOpenImmersion j ∧ j ≫ f = i ∧
      Set.range j = f ⁻¹' Set.range i := by
  have h : Set.range i ⊆ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
  let v := IsOpenImmersion.lift W.ι i h
  let j := v ≫ inv (f ∣_ W) ≫ (f ⁻¹ᵁ W).ι
  have hj : j ≫ f = i := by
    rw [show j = v ≫ inv (f ∣_ W) ≫ (f ⁻¹ᵁ W).ι from rfl, Category.assoc,
      Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.lift_fac _ _ _
  have hx (x : X) : f (j x) = i x := by rw [← Scheme.Hom.comp_apply, hj]
  refine ⟨j,inferInstance,hj,Set.ext fun z => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,(hx x).symm⟩
  · rintro ⟨x,he⟩
    have hz : f z ∈ W := he ▸ hi (Set.mem_range_self x)
    have hjx : f (j x) ∈ W := (hx x).symm ▸ hi (Set.mem_range_self x)
    let u : ↥(f ⁻¹ᵁ W) := ⟨j x,hjx⟩
    let w : ↥(f ⁻¹ᵁ W) := ⟨z,hz⟩
    have h' : (f ∣_ W) u = (f ∣_ W) w := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
      exact (hx x).trans he
    exact ⟨x,congrArg Subtype.val ((f ∣_ W).homeomorph.injective h')⟩

variable {k K A : Type} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A]

set_option backward.isDefEq.respectTransparency false in
theorem open_of_chart_equiv
    (γ : Spec (CommRingCat.of K) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
    (hγ : γ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (q : A →ₐ[k] K) (hq : Function.Injective q)
    {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ γ ⁻¹ᵁ U)
    (e : Γ(Y,U) ≃+* A) (he : ∀ r, q (e r) = pointEval γ U h r) :
    ∃ i : Spec (CommRingCat.of A) ⟶ Y, IsOpenImmersion i ∧
      i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧ Set.range i = (U : Set Y) := by
  let ψ : Γ(Y,U) ⟶ CommRingCat.of A := CommRingCat.ofHom e.toRingHom
  have hψ : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr e.bijective
  have hspec : Spec.preimage (hU.fromSpec ≫ π) ≫ ψ =
      CommRingCat.ofHom (algebraMap k A) := by
    ext a
    change e ((Spec.preimage (hU.fromSpec ≫ π)).hom a) = algebraMap k A a
    apply hq
    rw [he, q.commutes]
    exact RingHom.congr_fun (pointEval_over_base γ h hU π hγ) a
  refine ⟨Spec.map ψ ≫ hU.fromSpec,inferInstance,?_,?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ π), ← Spec.map_comp, hspec]
  · change Set.range (hU.fromSpec ∘ Spec.map ψ) = _
    have hu : Function.Surjective (Spec.map ψ) := (Spec.map ψ).homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hu,
      Set.image_univ, hU.range_fromSpec]

end ResolutionCharts
end
