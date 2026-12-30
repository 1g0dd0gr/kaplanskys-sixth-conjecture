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

public import LeanK6.Rigidity.ResolutionOfPairs.SchemeCharts

@[expose] public section

/-!
# Affine charts and their field-valued points

For each nonempty chart the quotient by the polynomial equations is the
coordinate ring of a single affine open of the resolution. Evaluation at
any zero of these equations gives a point of that open over the base field.
Its position relative to the boundary is detected by the distinguished
polynomial at the given zero.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

variable {k I : Type} [Field k] {Z : Scheme.{0}}
    {π : Z ⟶ Spec (CommRingCat.of k)} {E : Z.IdealSheafData}
    {H : Ideal (MvPolynomial I k)} {a : MvPolynomial I k}

set_option backward.isDefEq.respectTransparency false in
theorem IsPresentedChart.quotient_open (hc : IsPresentedChart π E H a) :
    ∃ j : Spec (CommRingCat.of (MvPolynomial I k ⧸ H)) ⟶ Z,
      IsOpenImmersion j ∧
      j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial I k ⧸ H))) ∧
      ∀ t : PrimeSpectrum (MvPolynomial I k ⧸ H),
        j t ∉ E.support ↔ Ideal.Quotient.mk H a ∉ t.asIdeal := by
  obtain ⟨B,ι,φ,hι,hφ,rfl,hbase,ha⟩ := hc
  let Q := MvPolynomial I k ⧸ RingHom.ker φ
  let e := RingHom.quotientKerEquivOfSurjective hφ
  let ψ : B ⟶ CommRingCat.of Q := CommRingCat.ofHom e.symm.toRingHom
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr e.symm.bijective
  have hψ : CommRingCat.ofHom (φ.comp C) ≫ ψ = CommRingCat.ofHom (algebraMap k Q) := by
    ext c
    exact RingHom.quotientKerEquivOfSurjective_symm_apply hφ (C c)
  refine ⟨Spec.map ψ ≫ ι,inferInstance,?_,?_⟩
  · rw [Category.assoc, hbase, ← Spec.map_comp, hψ]
  · intro t
    rw [support_comap] at ha
    have ht := (Set.ext_iff.mp ha) (Spec.map ψ t)
    change ι (Spec.map ψ t) ∉ E.support ↔ e.symm (φ a) ∉ t.asIdeal at ht
    rwa [show e.symm (φ a) = _ from RingHom.quotientKerEquivOfSurjective_symm_apply hφ a] at ht

def pointOfZero (H : Ideal (MvPolynomial I k)) (x : I → k) (hx : x ∈ zeroLocus k H) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (MvPolynomial I k ⧸ H)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift H (eval x) (fun p hp => hx p hp)))

set_option backward.isDefEq.respectTransparency false in
theorem IsPresentedChart.points (hc : IsPresentedChart π E H a) :
    ∃ j : Spec (CommRingCat.of (MvPolynomial I k ⧸ H)) ⟶ Z,
      IsOpenImmersion j ∧
      j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial I k ⧸ H))) ∧
      ∀ (x : I → k) (hx : x ∈ zeroLocus k H),
        pointOfZero H x hx ≫ j ≫ π = 𝟙 _ ∧
          ∀ t : PrimeSpectrum k, j (pointOfZero H x hx t) ∉ E.support ↔ eval x a ≠ 0 := by
  obtain ⟨j,hj,hbase,hcompl⟩ := hc.quotient_open
  refine ⟨j,hj,hbase,fun x hx => ⟨?_,?_⟩⟩
  · let f := Ideal.Quotient.lift H (eval x) (fun p hp => hx p hp)
    have hf : CommRingCat.ofHom (algebraMap k (MvPolynomial I k ⧸ H)) ≫
        CommRingCat.ofHom f = 𝟙 _ := by
      ext c
      exact eval_C (f := x) c
    rw [pointOfZero, hbase, ← Spec.map_comp, hf, Spec.map_id]
  · intro t
    rw [hcompl]
    change eval x a ∉ t.asIdeal ↔ _
    rw [Ideal.eq_bot_of_prime t.asIdeal, Ideal.mem_bot]

end ResolutionCharts
end
