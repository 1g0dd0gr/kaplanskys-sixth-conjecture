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

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! An irreducible matrix algebra with integral traces has a common
projective lattice over the ring of integers. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Low
open NumberField Module Matrix
open scoped nonZeroDivisors
set_option maxHeartbeats 800000

theorem projective_of_dedekind_finite (R M : Type*) [CommRing R] [IsDomain R]
    [IsDedekindDomain R] (nf : ¬ IsField R)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  letI : Module.Flat R M := by
    apply Module.flat_of_localized_maximal M
    intro P hP
    letI : P.IsPrime := hP.isPrime
    letI : IsDiscreteValuationRing (Localization.AtPrime P) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R
        (Ring.ne_bot_of_isMaximal_of_not_isField hP nf) _
    apply (Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).mp
    letI : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      Module.free_of_finite_type_torsion_free'
    exact Module.Flat.of_projective
  exact Module.Flat.projective_of_finitePresentation

universe u v
variable {Γ : Type v} [Group Γ]

theorem trace_common_denominator (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (B : Γ →* Matrix (Fin n) (Fin n) F)
    (tr : ∀g, IsIntegral ℤ (Matrix.trace (B g)))
    (full : Submodule.span F (Set.range B) = ⊤) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ g i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = d • B g i j := by
  classical
  have hm (i : Fin n × Fin n) : Matrix.single i.2 i.1 (1:F) ∈ Submodule.span F (Set.range B) :=
    full.symm ▸ Submodule.mem_top
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp.mp (hm i))
  let J := Σ i, ((c i).support : Set Γ)
  haveI : Finite J := by dsimp [J]; infer_instance
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰
    (fun v : J => c v.1 v.2.val)
  refine ⟨d.val, nonZeroDivisors.ne_zero d.property, fun g i j => ?_⟩
  let f : Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    (Matrix.traceLinearMap (Fin n) F F).comp (LinearMap.mulRight F (B g))
  have fe (v : Γ) : f (B v) = (B (v*g)).trace := by simp [f,map_mul]
  have one : f (Matrix.single j i (1:F)) = B g i j := by
    simp [f,Matrix.trace_single_mul]
  have eq : ∑ v ∈ (c (i,j)).support, c (i,j) v * (B (v*g)).trace = B g i j := by
    rw [←one,←hc (i,j),Finsupp.sum,map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul,fe,smul_eq_mul]
  apply (IsIntegralClosure.isIntegral_iff (A:=𝓞 F) (R:=ℤ)).mp
  rw [←eq, Finset.smul_sum]
  apply IsIntegral.sum
  intro v hv
  obtain ⟨a,ha⟩ := hd ⟨(i,j),v,hv⟩
  have z : IsIntegral ℤ (d.val • c (i,j) v) := ha ▸ a.isIntegral_coe
  rw [←smul_mul_assoc]
  exact z.mul (tr (v*g))

theorem common_lattice (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (B : Γ →* Matrix (Fin n) (Fin n) F)
    (tr : ∀g, IsIntegral ℤ (Matrix.trace (B g)))
    (full : Submodule.span F (Set.range B) = ⊤) :
    ∃ L : Submodule (𝓞 F) (Fin n → F), Module.Finite (𝓞 F) L ∧ Module.Projective (𝓞 F) L ∧
      (∀ x : Fin n → F, ∃ a : 𝓞 F, a ≠ 0 ∧ a • x ∈ L) ∧
      (∀ g x, x ∈ L → (B g).mulVec x ∈ L) := by
  classical
  let R := 𝓞 F
  let inc : (Fin n → R) →ₗ[R] (Fin n → F) :=
    LinearMap.pi (fun i => (Algebra.linearMap R F).comp (LinearMap.proj i))
  have inc_apply (x : Fin n → R) (i : Fin n) : inc x i = algebraMap R F (x i) := rfl
  obtain ⟨d,hd,clear⟩ := trace_common_denominator F n B tr full
  choose coeff hcoeff using clear
  let orb (q : Γ × (Fin n → R)) : Fin n → F := d • (B q.1).mulVec (inc q.2)
  let L : Submodule R (Fin n → F) := Submodule.span R (Set.range orb)
  have bound : L ≤ LinearMap.range inc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    refine ⟨fun i => ∑ j, coeff g i j * x j,funext fun i => ?_⟩
    simp only [inc_apply, Pi.smul_apply, orb, Matrix.mulVec, dotProduct, map_sum, map_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap R F (coeff g i j) = d • B g i j from hcoeff g i j, smul_mul_assoc]
  letI : Module.Finite R (LinearMap.range inc) :=
    Module.Finite.of_surjective inc.rangeRestrict (fun v => by
      obtain ⟨x,hx⟩ := v.property
      exact ⟨x,Subtype.ext hx⟩)
  letI : Module.Finite R L := Module.Finite.of_injective (Submodule.inclusion bound)
    (Submodule.inclusion_injective bound)
  refine ⟨L,inferInstance,projective_of_dedekind_finite R L (RingOfIntegers.not_isField F), ?_, ?_⟩
  · intro x
    obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ x
    choose y hy using ha
    refine ⟨d * a.val, mul_ne_zero hd (nonZeroDivisors.ne_zero a.property), ?_⟩
    have h : inc y = a.val • x := funext hy
    rw [mul_smul,←h]
    exact Submodule.subset_span ⟨(1,y),by simp [orb]⟩
  · intro g
    let M : (Fin n → F) →ₗ[R] (Fin n → F) := (B g).mulVecLin.restrictScalars R
    have le : L ≤ L.comap M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨h,y⟩,rfl⟩
      change M (d • (B h).mulVec (inc y)) ∈ L
      rw [map_smul]
      change d • (B g).mulVec ((B h).mulVec (inc y)) ∈ L
      rw [Matrix.mulVec_mulVec,←map_mul]
      exact Submodule.subset_span ⟨(g*h,y),rfl⟩
    exact fun x hx => le hx

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Low
end
