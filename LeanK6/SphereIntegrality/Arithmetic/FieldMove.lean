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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! An infinitesimal displacement of a transcendental scalar. Work over a
transcendence basis and lift across the corresponding formally étale
extension. This requires neither an embedding into the complex numbers nor
any cardinality bound on the set of parameters. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

universe u
open TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors
variable {K : Type u} [Field K]

theorem liftDual {A : Type u} [CommRing A] [Algebra A K] [Algebra.FormallySmooth A K]
    (f : A →+* TrivSqZeroExt K K) (hf : ∀ a, fst (f a) = algebraMap A K a) :
    ∃ g : K →+* TrivSqZeroExt K K, (∀ z, fst (g z) = z) ∧
      (∀ a, g (algebraMap A K a) = f a) := by
  letI : Algebra A (TrivSqZeroExt K K) := f.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[A] K :=
    { (fstHom K K K).toRingHom with commutes' := hf }
  have surj : Function.Surjective π := fun z => ⟨inl z,rfl⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2,?_⟩
    change (RingHom.ker π.toRingHom : Ideal (TrivSqZeroExt K K)) ^ 2 = ⊥
    rw [pow_two (RingHom.ker π.toRingHom : Ideal (TrivSqZeroExt K K))]
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change fst x = 0 at hx
    change fst y = 0 at hy
    change x*y = 0
    apply TrivSqZeroExt.ext <;> simp only [fst_mul,snd_mul,hx,hy,op_smul_eq_mul,smul_eq_mul,
      zero_mul,mul_zero,zero_add,fst_zero,snd_zero]
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) π surj nil
  exact ⟨g.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) π surj nil,g.commutes⟩

variable [CharZero K] {F : Type*} [Field F] [Algebra F K]

theorem move (z : K) (hz : Transcendental F z) :
    ∃ g : K →+* TrivSqZeroExt K K, (∀ a, fst (g a) = a) ∧
      (∀ b : F, snd (g (algebraMap F K b)) = 0) ∧ snd (g z) = 1 := by
  classical
  have hs : AlgebraicIndepOn F id ({z} : Set K) :=
    (algebraicIndependent_singleton_iff (ι := ↥({z} : Set K)) ⟨z,rfl⟩).mpr hz
  obtain ⟨t,ht,B⟩ := exists_isTranscendenceBasis_superset hs
  let x : t → K := Subtype.val
  let i : t := ⟨z,ht rfl⟩
  let A := Algebra.adjoin F (Set.range x)
  let E := IntermediateField.adjoin F (Set.range x)
  letI : Algebra.IsAlgebraic E K := B.isAlgebraic_field
  letI : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization A⁰
  letI : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  letI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.comp A E K
  let y (j : t) : TrivSqZeroExt K K := (x j, if j = i then 1 else 0)
  let e : MvPolynomial t F ≃ₐ[F] A := B.1.aevalEquiv
  let φ : MvPolynomial t F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval y
  let f : A →+* TrivSqZeroExt K K := (φ.comp e.symm.toAlgHom).toRingHom
  have hf (a : A) : fst (f a) = algebraMap A K a := by
    obtain ⟨P,rfl⟩ := e.surjective a
    change fst (φ (e.symm (e P))) = _
    rw [e.symm_apply_apply]
    have eq : (fstHom F K K).comp φ = MvPolynomial.aeval x := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
      rw [MvPolynomial.aeval_X]
      rfl
    exact (AlgHom.congr_fun eq P).trans (B.1.algebraMap_aevalEquiv P).symm
  obtain ⟨g,hg,hg'⟩ := liftDual f hf
  refine ⟨g,hg,?_,?_⟩
  · intro b
    rw [IsScalarTower.algebraMap_apply F A K,hg']
    have c : f (algebraMap F A b) = algebraMap F (TrivSqZeroExt K K) b :=
      (φ.comp e.symm.toAlgHom).commutes b
    rw [c]
    rfl
  have he : algebraMap A K (e (MvPolynomial.X i)) = z :=
    (B.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X x i)
  rw [← he,hg']
  change snd (MvPolynomial.aeval y (e.symm (e (MvPolynomial.X i)))) = 1
  rw [e.symm_apply_apply, MvPolynomial.aeval_X]
  simp [y]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
