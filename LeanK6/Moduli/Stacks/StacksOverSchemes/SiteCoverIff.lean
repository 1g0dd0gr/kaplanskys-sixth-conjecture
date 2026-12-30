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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteCover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory LeanK6.Divisibility.Algebraic.Affine
set_option synthInstance.maxSize 7000

namespace SiteCover

universe u

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem lift_character (f : A →ₐ[ℂ] B) (hf : f.toRingHom.FiniteType) (φ : A →ₐ[ℂ] ℂ)
    (q : Ideal B) (hq : q.IsPrime) (eq : q.comap f.toRingHom = RingHom.ker φ.toRingHom) :
    ∃ ψ : B →ₐ[ℂ] ℂ, ψ.comp f = φ := by
  obtain ⟨n,hn,hle⟩ := Ideal.exists_le_maximal q hq.ne_top
  let := Ideal.Quotient.field n
  have hfac : (algebraMap ℂ (B ⧸ n)).comp φ.toRingHom =
      (Ideal.Quotient.mk n).comp f.toRingHom := by
    apply RingHom.ext
    intro a
    change Ideal.Quotient.mk n (algebraMap ℂ B (φ a)) = Ideal.Quotient.mk n (f a)
    apply Ideal.Quotient.eq.mpr
    rw [← f.commutes,← map_sub]
    apply hle
    change algebraMap ℂ A (φ a) - a ∈ q.comap f.toRingHom
    rw [eq]
    change φ (algebraMap ℂ A (φ a) - a) = 0
    rw [map_sub,φ.commutes]
    exact sub_self _
  have hft : Algebra.FiniteType ℂ (B ⧸ n) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := φ.toRingHom)
    rw [hfac]
    exact hf.comp_surjective Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ n)
  let e : ℂ ≃ₐ[ℂ] B ⧸ n := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ n))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ n),AlgHom.ext fun a => ?_⟩
  change e.symm (((Ideal.Quotient.mk n).comp f.toRingHom) a) = φ a
  rw [← hfac]
  exact e.symm_apply_apply (φ a)

abbrev complexPoint : Site := Opposite.op (CommAlgCat.of ℂ ℂ)

def pointTopology : GrothendieckTopology Site where
  sieves X := {R | ∀ φ : complexPoint ⟶ X, R φ}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f h φ := h (φ ≫ f)
  transitive' _ _ h R hr φ := by
    have he : R (𝟙 complexPoint ≫ φ) := hr (h φ) (𝟙 complexPoint)
    rwa [Category.id_comp] at he

theorem etale_le_pointTopology : etaleTopology ≤ pointTopology := by
  apply (etale_le_iff _).mpr
  intro S R h φ
  obtain ⟨T,f,hf,he,q,hq,eq⟩ := h (RingHom.ker φ.unop.hom.toRingHom)
    (RingHom.ker_isPrime _)
  have hft := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).2.2
  obtain ⟨ψ,hψ⟩ := lift_character f.unop.hom hft φ.unop.hom q hq eq
  have e : (CommAlgCat.ofHom ψ).op ≫ f = φ := by
    apply Quiver.Hom.unop_inj
    exact CommAlgCat.hom_ext hψ
  rw [← e]
  exact R.downward_closed hf _

variable {ι : Type u} {S : Affine} {W : ι → Affine} (p : ∀ i, Regular (W i) S)

theorem points_of_covering (h : sieve p ∈ etaleTopology (spec S)) : OnPoints p := by
  intro x
  let φ : complexPoint ⟶ spec S := (CommAlgCat.ofHom (evaluate x)).op
  have hmem : sieve p φ := etale_le_pointTopology _ h φ
  obtain ⟨i,a,e⟩ := (mem_sieve_iff p φ).mp hmem
  refine ⟨i,push a.unop.hom (W i).universal,evaluate_injective ?_⟩
  change evaluate ((p i).app _) = evaluate x
  rw [← Regular.evaluate_pullCoord,evaluate_push_universal]
  exact congrArg (fun g : complexPoint ⟶ spec S => g.unop.hom) e.symm

theorem covering_iff_points (h : ∀ i, (p i).pullCoord.toRingHom.Etale) :
    sieve p ∈ etaleTopology (spec S) ↔ OnPoints p :=
  ⟨points_of_covering p,covering p h⟩

theorem covering_iff_primes (h : ∀ i, (p i).pullCoord.toRingHom.Etale) :
    sieve p ∈ etaleTopology (spec S) ↔ OnPrimes p :=
  (covering_iff_points p h).trans (points_iff_primes p h)

theorem covering_iff_jointlyEtale (h : ∀ i, (p i).pullCoord.toRingHom.Etale) :
    sieve p ∈ etaleTopology (spec S) ↔ JointlyEtale (sieve p) :=
  (covering_iff_points p h).trans (jointlyEtale_iff_points p h).symm

end SiteCover

end LeanK6.Divisibility.Algebraic.Fibered
end
