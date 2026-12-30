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

public import LeanK6.Moduli.UniversalCurve.Fibers.Fiber
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal
open scoped TensorProduct

variable {R A B K : Type} [CommRing R] [CommRing A] [CommRing B]
    [Field K] [IsAlgClosed K]

theorem affine_point (K B : Type) [Field K] [IsAlgClosed K] [CommRing B]
    [Nontrivial B] [Algebra K B] [Algebra.FiniteType K B] : Nonempty (B →ₐ[K] K) := by
  obtain ⟨q,hq⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field q
  have : Algebra.FiniteType K (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K q) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ q)
  let e : K ≃ₐ[K] B ⧸ q := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K q)⟩

theorem specialize [IsDomain B] [Algebra R B] [Algebra R K] [Algebra.FiniteType R B]
    (h : Function.Injective (algebraMap R B)) (k : Function.Injective (algebraMap R K)) :
    Nonempty (B →ₐ[R] K) := by
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R K B k h
  obtain ⟨g⟩ := affine_point K (K ⊗[R] B)
  exact ⟨(g.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

theorem desc_injective {I : Ideal A} (f : A →+* B) (hf : ∀ a, a ∈ I ↔ f a = 0) :
    Function.Injective (Ideal.Quotient.lift I f (fun a => (hf a).mp)) := by
  intro x y e
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.mpr ((hf _).mpr ((map_sub f a b).trans (sub_eq_zero.mpr e)))

variable [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ K]

theorem lift_geometric (f : A →ₐ[ℂ] B) (hf : f.toRingHom.FiniteType) (φ : A →ₐ[ℂ] K)
    (q : Ideal B) (hq : q.IsPrime) (e : q.comap f.toRingHom = RingHom.ker φ.toRingHom) :
    ∃ ψ : B →ₐ[ℂ] K, ψ.comp f = φ := by
  let p := RingHom.ker φ.toRingHom
  let u := (Ideal.Quotient.mk q).comp f.toRingHom
  have h (a : A) : a ∈ p ↔ u a = 0 := by
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.of_eq (congrArg (fun I : Ideal A => a ∈ I) e.symm)
  let U := Ideal.Quotient.lift p u (fun a => (h a).mp)
  let V := Ideal.Quotient.lift p φ.toRingHom (fun _ a => a)
  let := U.toAlgebra
  let := V.toAlgebra
  have H : Algebra.FiniteType (A ⧸ p) (B ⧸ q) :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType
      (f := Ideal.Quotient.mk p) (hf.comp_surjective Ideal.Quotient.mk_surjective))
  obtain ⟨g⟩ := specialize (R:=A ⧸ p) (B:=B ⧸ q) (K:=K) (desc_injective u h)
    (desc_injective (I:=p) φ.toRingHom (fun _ => Iff.rfl))
  let w := g.toRingHom.comp (Ideal.Quotient.mk q)
  have hw (a : A) : w (f a) = φ a := g.commutes (Ideal.Quotient.mk p a)
  have hw' (c : ℂ) : w (algebraMap ℂ B c) = algebraMap ℂ K c := by
    rw [← f.commutes,hw,φ.commutes]
  exact ⟨{ __ := w, commutes' := hw' }, AlgHom.ext hw⟩

abbrev spec (K : Type) [CommRing K] [Algebra ℂ K] : Site := op (CommAlgCat.of ℂ K)

def geometricTopology (K : Type) [Field K] [Algebra ℂ K] : GrothendieckTopology Site where
  sieves X := {R | ∀ φ : spec K ⟶ X, R φ}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f h φ := h (φ ≫ f)
  transitive' _ _ h R hr φ := by
    have he : R (𝟙 (spec K) ≫ φ) := hr (h φ) (𝟙 (spec K))
    rwa [Category.id_comp] at he

theorem geometric_cover (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] :
    etaleTopology ≤ geometricTopology K := by
  apply (etale_le_iff _).mpr
  intro S R h φ
  obtain ⟨T,f,hf,he,q,hq,eq⟩ := h (RingHom.ker φ.unop.hom.toRingHom)
    (RingHom.ker_isPrime _)
  have hft := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).2.2
  obtain ⟨ψ,hψ⟩ := lift_geometric (K:=K) f.unop.hom hft φ.unop.hom q hq eq
  have e : (CommAlgCat.ofHom ψ).op ≫ f = φ :=
    Quiver.Hom.unop_inj (CommAlgCat.hom_ext hψ)
  rw [← e]
  exact R.downward_closed hf _

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
