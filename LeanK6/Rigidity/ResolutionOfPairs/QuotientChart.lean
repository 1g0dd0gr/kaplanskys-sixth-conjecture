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

public import LeanK6.Rigidity.ResolutionOfPairs.SchemePoints

@[expose] public section

/-!
# Changing chart rings to the polynomial quotients

The affine chart morphism and the common field-valued point both transport
along the first isomorphism theorem. This also records the image of each
chart and its boundary equation.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

variable {k K I T : Type} [Field k] [Field K] [Algebra k K] [CommRing T] {Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem quotient_chart_of_presentation
    (π : Z ⟶ Spec (CommRingCat.of k)) (E : Z.IdealSheafData)
    (γ : Spec (CommRingCat.of K) ⟶ Z) (s : Spec (CommRingCat.of T) ⟶ Z)
    [IsOpenImmersion s] (e : T →+* K) (he : Function.Injective e)
    (heγ : Spec.map (CommRingCat.ofHom e) ≫ s = γ)
    (H : Ideal (MvPolynomial I k)) (a : MvPolynomial I k) (v : I → K)
    (φ : MvPolynomial I k →+* T) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = H)
    (hbase : s ≫ π = Spec.map (CommRingCat.ofHom (φ.comp C)))
    (ha : ((E.comap s).support : Set (Spec (CommRingCat.of T)))ᶜ =
      (PrimeSpectrum.basicOpen (φ a) : Set (PrimeSpectrum T)))
    (hv : ∀ p, e (φ p) = aeval v p) :
    let Q := MvPolynomial I k ⧸ H
    ∃ (ι : Spec (CommRingCat.of Q) ⟶ Z) (ξ : Q →+* K),
      IsOpenImmersion ι ∧
      ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k Q)) ∧
      (∀ t : PrimeSpectrum Q, ι t ∉ E.support ↔ Ideal.Quotient.mk H a ∉ t.asIdeal) ∧
      Function.Injective ξ ∧ (∀ p, ξ (Ideal.Quotient.mk H p) = aeval v p) ∧
      Spec.map (CommRingCat.ofHom ξ) ≫ ι = γ ∧ Set.range ι = Set.range s := by
  subst H
  let Q := MvPolynomial I k ⧸ RingHom.ker φ
  let r := RingHom.quotientKerEquivOfSurjective hφ
  let ψ : CommRingCat.of T ⟶ CommRingCat.of Q := CommRingCat.ofHom r.symm.toRingHom
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr r.symm.bijective
  have hψ : CommRingCat.ofHom (φ.comp C) ≫ ψ = CommRingCat.ofHom (algebraMap k Q) := by
    ext c
    exact RingHom.quotientKerEquivOfSurjective_symm_apply hφ (C c)
  let ξ := e.comp r.toRingHom
  have hξ : ψ ≫ CommRingCat.ofHom ξ = CommRingCat.ofHom e := by
    ext t
    exact congrArg e (r.apply_symm_apply t)
  refine ⟨Spec.map ψ ≫ s, ξ, inferInstance, ?_, ?_, he.comp r.injective, hv, ?_, ?_⟩
  · rw [Category.assoc, hbase, ← Spec.map_comp, hψ]
  · intro t
    rw [support_comap] at ha
    have ht := (Set.ext_iff.mp ha) (Spec.map ψ t)
    change s (Spec.map ψ t) ∉ E.support ↔ r.symm (φ a) ∉ t.asIdeal at ht
    rwa [show r.symm (φ a) = _ from RingHom.quotientKerEquivOfSurjective_symm_apply hφ a] at ht
  · rw [← Category.assoc, ← Spec.map_comp, hξ, heγ]
  · change Set.range (s ∘ Spec.map ψ) = _
    have hu : Function.Surjective (Spec.map ψ) := (Spec.map ψ).homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hu, Set.image_univ]

end ResolutionCharts
end
