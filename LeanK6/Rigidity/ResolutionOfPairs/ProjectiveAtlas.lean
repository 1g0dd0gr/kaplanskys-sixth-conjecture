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

public import LeanK6.Rigidity.ResolutionOfPairs.PivotCompatibility

@[expose] public section

/-!
# Affine opens of a projective graph

Every active coordinate gives a ring of normalized coordinates and a
chart of the resolved scheme. The charts cover and share a single
function-field point. These identities force agreement on overlaps
and identify the inclusion of the original affine variety.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {k K A I : Type} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
    {Z : Scheme.{0}}

abbrev graphRing (k : Type) [Field k] [Algebra k A] (F : I → A) (i : I) :=
  MvPolynomial I k ⧸ chartIdeal k F i

structure ProjectiveAtlas (q : A →ₐ[k] K) (F : I → A) (a : I → MvPolynomial I k)
    (π : Z ⟶ Spec (CommRingCat.of k)) (j : Spec (CommRingCat.of A) ⟶ Z)
    (E : Z.IdealSheafData) where
  ι : ∀ (i : I) (_ : q (F i) ≠ 0), Spec (CommRingCat.of (graphRing k F i)) ⟶ Z
  immersion : ∀ i (h : q (F i) ≠ 0), IsOpenImmersion (ι i h)
  base : ∀ i (h : q (F i) ≠ 0), ι i h ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (graphRing k F i)))
  boundary : ∀ i (h : q (F i) ≠ 0) (t : PrimeSpectrum (graphRing k F i)),
    ι i h t ∉ E.support ↔ Ideal.Quotient.mk (chartIdeal k F i) (a i) ∉ t.asIdeal
  cover : ∀ z : Z, ∃ i, ∃ h : q (F i) ≠ 0, z ∈ Set.range (ι i h)
  ξ : ∀ (i : I) (_ : q (F i) ≠ 0), graphRing k F i →+* K
  inj : ∀ i (h : q (F i) ≠ 0), Function.Injective (ξ i h)
  eval : ∀ i (h : q (F i) ≠ 0) p, ξ i h (Ideal.Quotient.mk (chartIdeal k F i) p) =
    aeval (normalized F i q) p
  generic : ∀ i (h : q (F i) ≠ 0), Spec.map (CommRingCat.ofHom (ξ i h)) ≫ ι i h =
    Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j

namespace ProjectiveAtlas

variable {q : A →ₐ[k] K} {F : I → A} {a : I → MvPolynomial I k}
    {π : Z ⟶ Spec (CommRingCat.of k)} {j : Spec (CommRingCat.of A) ⟶ Z}
    {E : Z.IdealSheafData} (C : ProjectiveAtlas q F a π j E)

include C in
theorem presented (i : I) (hi : q (F i) ≠ 0) :
    IsPresentedChart π E (chartIdeal k F i) (a i) := by
  refine ⟨CommRingCat.of (graphRing k F i), C.ι i hi, Ideal.Quotient.mk _,
    C.immersion i hi, Ideal.Quotient.mk_surjective, Ideal.mk_ker, C.base i hi, ?_⟩
  rw [Scheme.IdealSheafData.support_comap]
  ext t
  exact C.boundary i hi t

set_option backward.isDefEq.respectTransparency false in
theorem support (i : I) (hi : q (F i) ≠ 0)
    (x : I → k) (hx : x ∈ zeroLocus k (chartIdeal k F i)) (t : PrimeSpectrum k) :
    (pointOfZero _ x hx ≫ C.ι i hi) t ∉ E.support ↔ MvPolynomial.eval x (a i) ≠ 0 := by
  change C.ι i hi (pointOfZero _ x hx t) ∉ E.support ↔ _
  rw [C.boundary]
  change MvPolynomial.eval x (a i) ∉ t.asIdeal ↔ _
  rw [Ideal.eq_bot_of_prime t.asIdeal, Ideal.mem_bot]

theorem point_base (i : I) (hi : q (F i) ≠ 0)
    (x : I → k) (hx : x ∈ zeroLocus k (chartIdeal k F i)) :
    (pointOfZero _ x hx ≫ C.ι i hi) ≫ π = 𝟙 _ := by
  let H := chartIdeal k F i
  let u := Ideal.Quotient.lift H (MvPolynomial.eval x) (fun p hp => hx p hp)
  have hu : CommRingCat.ofHom (algebraMap k (graphRing k F i)) ≫ CommRingCat.ofHom u =
      𝟙 _ := by
    ext c
    exact eval_C (f := x) c
  rw [Category.assoc, C.base, pointOfZero, ← Spec.map_comp, hu, Spec.map_id]

variable [IsSeparated π]

theorem affine (hq : Function.Injective q)
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (i : I) (hi : q (F i) ≠ 0)
    (u : A →ₐ[k] k) (hu : u (F i) ≠ 0)
    (x : I → k) (hx : x ∈ zeroLocus k (chartIdeal k F i))
    (he : x = normalized F i u) :
    pointOfZero _ x hx ≫ C.ι i hi = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ j := by
  subst x
  symm
  exact compare_on_pivot F i π _ j (C.ι i hi) hj (C.base i hi)
    q.toRingHom (C.ξ i hi) (C.generic i hi).symm q.commutes hq hi (C.eval i hi)
    u.toRingHom u.commutes hu _ (fun _ => rfl)

theorem overlap (i l : I) (hi : q (F i) ≠ 0) (hl : q (F l) ≠ 0)
    (x y : I → k) (hx : x ∈ zeroLocus k (chartIdeal k F i))
    (hy : y ∈ zeroLocus k (chartIdeal k F l))
    (hn : x l ≠ 0) (he : ∀ r, y r = x r / x l) :
    pointOfZero _ x hx ≫ C.ι i hi = pointOfZero _ y hy ≫ C.ι l hl := by
  let H := chartIdeal k F i
  let b : I → graphRing k F i := fun r => Ideal.Quotient.mk H (X r)
  have hb (r : I) : C.ξ i hi (b r) = q (F r) / q (F i) :=
    (C.eval i hi (X r)).trans (aeval_X _ _)
  have hn' : C.ξ i hi (b l) ≠ 0 := (hb l).trans_ne (div_ne_zero hl hi)
  have hratio : (fun r => C.ξ i hi (b r) / C.ξ i hi (b l)) = normalized F l q := by
    funext r
    rw [hb, hb, div_div_div_cancel_right₀ hi]
    rfl
  let u := Ideal.Quotient.lift H (MvPolynomial.eval x) (fun p hp => hx p hp)
  have hu (r : I) : u (b r) = x r := eval_X (f := x) r
  have hrow : (fun r => u (b r) / u (b l)) = y := by
    funext r
    rw [hu,hu,← he]
  refine compare_on_pivot b l π _ (C.ι i hi) (C.ι l hl) (C.base i hi) (C.base l hl)
    (C.ξ i hi) (C.ξ l hl) ((C.generic i hi).trans (C.generic l hl).symm)
    ?_ (C.inj i hi) hn' ?_ u ?_ ((hu l).trans_ne hn) _ ?_
  · intro c
    exact (C.eval i hi (MvPolynomial.C c)).trans (aeval_C _ _)
  · intro p
    rw [hratio]
    exact C.eval l hl p
  · intro c
    exact eval_C (f := x) c
  · intro p
    rw [hrow]
    rfl

end ProjectiveAtlas

end ResolutionCharts
end
