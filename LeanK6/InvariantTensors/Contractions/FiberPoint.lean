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

public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# From membership in the image to a point over a finite extension (§5.3)

Base change the integral subscheme upstairs to the field of the
generic point of the chosen curve. This fibre is nonempty. A maximal
ideal supplies a point over a finite extension by Zariski's lemma.
Use a fixed algebraic closure to realize this extension.
-/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors
open scoped TensorProduct

variable {A B L E : Type*} [CommRing A] [CommRing B] [Field L] [Field E] [IsAlgClosed E]

theorem point_above_embedding [IsDomain B] (f : A →+* B)
    (hf : Function.Injective f) (hft : f.FiniteType)
    (e : A →+* L) (he : Function.Injective e) (ι : L →+* E) :
    ∃ ψ : B →+* E, ψ.comp f = ι.comp e := by
  let _ := f.toAlgebra
  let _ := e.toAlgebra
  let _ := ι.toAlgebra
  have hB : Algebra.FiniteType A B := hft
  let C := L ⊗[A] B
  have hC : Nontrivial C :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A L B he hf
  obtain ⟨m,hm⟩ := Ideal.exists_maximal C
  let _ := Ideal.Quotient.field m
  have hfin : Module.Finite L (C ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing L _
  let j : C ⧸ m →ₐ[L] E := IsAlgClosed.lift
  let u : B →ₐ[A] C := Algebra.TensorProduct.includeRight
  let v : C →ₐ[L] E := j.comp (Ideal.Quotient.mkₐ L m)
  refine ⟨v.toRingHom.comp u.toRingHom,?_⟩
  apply RingHom.ext
  intro x
  change v (u (algebraMap A B x)) = algebraMap L E (algebraMap A L x)
  rw [u.commutes, IsScalarTower.algebraMap_apply A L C, v.commutes]

theorem point_above_prime (f : A →+* B) (hft : f.FiniteType) (q : Ideal A)
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap f = q)
    (e : A ⧸ q →+* L) (he : Function.Injective e) (ι : L →+* E) :
    ∃ ψ : B →+* E, ∀ a, ψ (f a) = ι (e (Ideal.Quotient.mk q a)) := by
  let v := Ideal.quotientMap Q f hQ.ge
  have hv : Function.Injective v := Ideal.quotientMap_injective' hQ.le
  have hva : v.comp (Ideal.Quotient.mk q) = (Ideal.Quotient.mk Q).comp f :=
    Ideal.quotientMap_comp_mk _
  have ht : v.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk q)
    rw [hva]
    exact hft.comp_surjective Ideal.Quotient.mk_surjective
  obtain ⟨θ,hθ⟩ := point_above_embedding v hv ht e he ι
  refine ⟨θ.comp (Ideal.Quotient.mk Q),fun a => ?_⟩
  exact DFunLike.congr_fun hθ (Ideal.Quotient.mk q a)

end LeanK6.IntegralTensors
