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

public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Hironaka.Scheme.Snc.Defs
public import LeanK6.Rigidity.ResolutionOfPairs.LocalCharts
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-!
# The boundary in the local ring of an affine chart

The stalk of the pullback ideal is the extension of the stalk of the
boundary. Equality of support identifies its radical with that of the
single equation. Applying the stalk isomorphism to a regular system of
parameters makes its boundary components explicit in the localization.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData IsLocalRing

variable {Y : Scheme.{0}} {B : Type} [CommRing B]

theorem radical_stalk_eq {E F : Y.IdealSheafData} (h : E.radical = F.radical) (x : Y) :
    (E.stalkIdeal x).radical = (F.stalkIdeal x).radical := by
  obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : Y.affineOpens := ⟨V,hV⟩
  rw [stalkIdeal_eq_map_germ E U hx, stalkIdeal_eq_map_germ F U hx]
  exact map_radical_eq _ (congrArg (fun I => I.ideal U) h)

set_option backward.isDefEq.respectTransparency false in
theorem stalk_spec_radical (E : (Spec (CommRingCat.of B)).IdealSheafData) (a : B)
    (ha : (E.support : Set (Spec (CommRingCat.of B)))ᶜ =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B))) (x : PrimeSpectrum B) :
    (E.stalkIdeal x).radical =
      (Ideal.span {(StructureSheaf.toStalk B x).hom a}).radical := by
  have h := radical_stalk_eq (radical_eq_of_spec B a E ha) x
  rw [stalkIdeal_ofIdealTop, Ideal.map_map, Ideal.map_span, Set.image_singleton] at h
  exact h

def openStalkEquiv {Z : Scheme.{0}} (f : Z ⟶ Y) [IsOpenImmersion f] (z : Z) :
    Y.presheaf.stalk (f z) ≃+* Z.presheaf.stalk z :=
  (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv

variable (j : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j]

def chartStalkIso (x : PrimeSpectrum B) :
    Y.presheaf.stalk (j x) ≃+* Localization.AtPrime x.asIdeal :=
  (openStalkEquiv j x).trans
    (Spec.stalkIso (CommRingCat.of B) x).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem boundary_stalk_radical (E : Y.IdealSheafData) (a : B)
    (ha : ((E.comap j).support : Set (Spec (CommRingCat.of B)))ᶜ =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B))) (x : PrimeSpectrum B) :
    ((E.stalkIdeal (j x)).map (chartStalkIso j x).toRingHom).radical =
      (Ideal.span {algebraMap B (Localization.AtPrime x.asIdeal) a}).radical := by
  let e := (Spec.stalkIso (CommRingCat.of B) x).commRingCatIsoToRingEquiv
  have h := map_radical_eq e.toRingHom (stalk_spec_radical (E.comap j) a ha x)
  rw [stalkIdeal_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton] at h
  rw [← spec_stalkIso_toStalk B x a]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem boundary_parameters (E : Y.IdealSheafData) (hE : E.IsSncBoundary) (a : B)
    (ha : ((E.comap j).support : Set (Spec (CommRingCat.of B)))ᶜ =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B))) (x : PrimeSpectrum B)
    {m : ℕ} (hm : ringKrullDim (Localization.AtPrime x.asIdeal) = m) :
    let T := Localization.AtPrime x.asIdeal
    ∃ (z : Fin m → T) (s : Finset (Fin m)),
      Ideal.span (Set.range z) = maximalIdeal T ∧
      (Ideal.span {algebraMap B T a}).radical =
        (Ideal.span {∏ i ∈ s, z i}).radical := by
  have hx : j x ∈ (⊥ : Y.IdealSheafData).support := by rw [support_bot]; trivial
  obtain ⟨n,z,⟨hz,hn⟩,hmin,_⟩ := hE (j x) hx
  have hnm : n = m := by
    rw [ringKrullDim_eq_of_ringEquiv (chartStalkIso j x), hm] at hn
    exact_mod_cast hn
  subst n
  exact parameters_map (chartStalkIso j x) z hz (E.stalkIdeal (j x)) hmin
    (algebraMap B (Localization.AtPrime x.asIdeal) a)
    (boundary_stalk_radical j E a ha x).symm

end ResolutionCharts
end

/-!
# Invariance of the boundary condition under an open immersion

The source and target stalks are isomorphic. Transport the generating
parameters and use the bijection of minimal primes under the isomorphism.
This lets us move the boundary back along an isomorphism over the
initial projective model.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData IsLocalRing

variable {Y Z : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem boundary_of_open_immersion (f : Z ⟶ Y) [IsOpenImmersion f]
    (E : Y.IdealSheafData) (hE : E.IsSncBoundary) :
    (E.comap f).IsSncBoundary := by
  intro z _
  have hz : f z ∈ (⊥ : Y.IdealSheafData).support := by rw [support_bot]; trivial
  obtain ⟨n,u,⟨hspan,hdim⟩,hmin,s,hs⟩ := hE (f z) hz
  let e := (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv
  let φ := (f.stalkMap z).hom
  have hbij : Function.Bijective φ := e.bijective
  refine ⟨n, φ ∘ u, ⟨?_, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩, ?_, s, ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span, hspan]
    exact map_maximalIdeal_of_surjective φ hbij.surjective
  · rw [stalkIdeal_comap]
    intro P hP
    have hm := Ideal.comap_minimalPrimes_eq_of_surjective (f := φ) hbij.surjective
      ((E.stalkIdeal (f z)).map φ)
    rw [Ideal.comap_map_of_bijective φ hbij] at hm
    have hp : P.comap φ ∈ (E.stalkIdeal (f z)).minimalPrimes := by
      rw [hm]
      exact ⟨P,hP,rfl⟩
    obtain ⟨i,hi⟩ := hmin _ hp
    refine ⟨i,?_⟩
    rw [← Ideal.map_comap_of_surjective φ hbij.surjective P, hi, Ideal.map_span,
      Set.image_singleton]
    rfl
  · change (⊥ : Z.IdealSheafData).stalkIdeal z = Ideal.span ((fun i => φ (u i)) '' ↑s)
    rw [← Set.image_image φ u, ← Ideal.map_span, ← hs]
    have h := stalkIdeal_comap (⊥ : Y.IdealSheafData) f z
    rw [comap_bot] at h
    exact h

end ResolutionCharts
end
