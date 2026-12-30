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

public import LeanK6.InvariantTensors.OrbitClosure.Closed
public import LeanK6.InvariantTensors.OrbitClosure.Surjective

/-! # Surjectivity of the mixed tensor orbit map after scalar extension -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit Split MvPolynomial

variable {I J k E : Type*} [Field k] [IsAlgClosed k] [Field E] [IsAlgClosed E]
    [Fintype I] [Finite J] (d : I → ℕ) (s t : J → List I)
    (x : Coefficient d s t → k)

omit [Finite J] [IsAlgClosed k] in
theorem restrict_eval (ρ : model d s t k x →ₐ[k] k) (P : MvPolynomial (Coefficient d s t) k) :
    ρ ((restriction d s t k x).rangeRestrict P) =
      eval (ρ ∘ variableImage d s t k x) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [eval_C,← MvPolynomial.algebraMap_eq,(restriction d s t k x).rangeRestrict.commutes]
    exact ρ.commutes c
  | add P Q ih jh => rw [map_add,map_add,ih,jh,map_add]
  | mul_X P i ih =>
    rw [map_mul,map_mul,ih,map_mul,eval_X]
    congr 1
    exact congrArg ρ (Subtype.ext (aeval_X (R := k) (tuple d s t x) i))

omit [Finite J] [IsAlgClosed k] in
theorem model_point [Infinite k] (ρ : model d s t k x →ₐ[k] k) :
    OnClosure d s t x (ρ ∘ variableImage d s t k x) := by
  intro P hp
  have h0 : (restriction d s t k x).rangeRestrict P = 0 :=
    Subtype.ext ((restrict_zero d s t x P).mpr hp)
  rw [← restrict_eval,h0,map_zero]

theorem point_surj (h : ∀ y, OnClosure d s t x y → (relative d s t x y).Finite)
    (ρ : model d s t k x →ₐ[k] k) :
    ∃ φ : Coord d k →+* k, φ.comp (algebraMap (model d s t k x) (Coord d k)) =
      ρ.toRingHom := by
  have ho := model_point d s t x ρ
  obtain ⟨g,hg,he⟩ := closed_orbit d s t x _ ho (h _ ho)
  refine ⟨point d (RingHom.id k) g hg,RingHom.ext fun z => ?_⟩
  obtain ⟨P,rfl⟩ := (restriction d s t k x).rangeRestrict_surjective z
  change point d (RingHom.id k) g hg (restriction d s t k x P) =
    ρ ((restriction d s t k x).rangeRestrict P)
  rw [coordinates d s t x _ rfl,he,restrict_eval]

/-- Over an algebraically closed extension, any solution of the defining equations over k
is obtained by a change of bases. -/
theorem orbit_extension (h : ∀ y, OnClosure d s t x y → (relative d s t x y).Finite)
    (ι : k →+* E) (y : Coefficient d s t → E)
    (hy : ∀ P : MvPolynomial (Coefficient d s t) k,
      (∀ g, IsGauge d g → eval (transformed d s t x g) P = 0) →
      eval₂Hom ι y P = 0) :
    ∃ g, IsGauge d g ∧ transformed d s t (ι ∘ x) g = y := by
  let _ := ι.toAlgebra
  let f := (restriction d s t k x).rangeRestrict
  have hf := (restriction d s t k x).rangeRestrict_surjective
  have he : RingHom.ker f.toRingHom ≤ RingHom.ker (aeval (R := k) y).toRingHom := by
    intro P hP
    have he : restriction d s t k x P = 0 :=
      congrArg (fun z : model d s t k x => (z : Coord d k)) (show f P = 0 from hP)
    exact hy P ((restrict_zero d s t x P).mp he)
  let v := AlgHom.liftOfSurjective f hf (aeval y) he
  have hA := model_finite d s t k x
  obtain ⟨ψ,hψ⟩ := surj_base _ (orbit_ft d s t x) (point_surj d s t x h) v.toRingHom
  have hbase : ψ.comp (inc d k) = ι := RingHom.ext fun r =>
    (DFunLike.congr_fun hψ (algebraMap k (model d s t k x) r)).trans (v.commutes r)
  have ha : ψ ∘ tuple d s t x = y := by
    funext i
    have hi : f (X i) = variableImage d s t k x i := Subtype.ext (aeval_X (R := k) (tuple d s t x) i)
    have hw := AlgHom.liftOfSurjective_apply f hf (aeval y) he (X i)
    rw [hi,aeval_X] at hw
    exact (DFunLike.congr_fun hψ (variableImage d s t k x i)).trans hw
  rw [map_tuple,hbase] at ha
  exact ⟨_,specializing d ψ,ha⟩

end LeanK6.Closure
