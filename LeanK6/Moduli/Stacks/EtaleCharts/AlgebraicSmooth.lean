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

public import LeanK6.Moduli.Stacks.EtaleCharts.Criteria
public import LeanK6.Moduli.Stacks.Properness.CoordinateRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

namespace AlgebraicSmooth

variable {I : Type} [Fintype I] {B : Type} [CommRing B] [Algebra ℂ B]

def jac (x : I → B) (p : MvPolynomial I ℂ) (v : I → B) : B :=
  ∑ i, aeval x (pderiv i p) * v i

theorem jac_zero (x : I → B) (p : MvPolynomial I ℂ) : jac x p 0 = 0 := by
  simp [jac]

theorem jac_add (x : I → B) (p : MvPolynomial I ℂ) (v w : I → B) :
    jac x p (v+w) = jac x p v + jac x p w := by
  simp only [jac,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem jac_smul (x : I → B) (p : MvPolynomial I ℂ) (b : B) (v : I → B) :
    jac x p (b • v) = b * jac x p v := by
  simp only [jac,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem jac_mul (x : I → B) (p q : MvPolynomial I ℂ) (v : I → B) :
    jac x (p*q) v = aeval x p * jac x q v + aeval x q * jac x p v := by
  simp only [jac,pderiv_mul,map_add,map_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  simp only [mul_left_comm]

theorem jac_X (x : I → B) (i : I) (v : I → B) : jac x (X i) v = v i := by
  classical
  rw [jac,Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro j _ h
    simp [pderiv_X,h.symm]
  · simp

theorem jac_sum (x : I → B) {K : Type} [Fintype K] (q : K → MvPolynomial I ℂ) (v : I → B) :
    jac x (∑ k, q k) v = ∑ k, jac x (q k) v := by
  simp only [jac,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

variable {J : Ideal B}

theorem jac_mem (x : I → B) (p : MvPolynomial I ℂ) {v : I → B} (hv : ∀ i, v i ∈ J) :
    jac x p v ∈ J :=
  J.sum_mem fun i _ => J.mul_mem_left _ (hv i)

omit [Algebra ℂ B] in
theorem mul_eq_zero_of_square (hJ : J ^ 2 = ⊥) {a b : B} (ha : a ∈ J) (hb : b ∈ J) : a * b = 0 := by
  have hm := Ideal.mul_mem_mul ha hb
  rwa [← pow_two,hJ,Ideal.mem_bot] at hm

theorem taylor (hJ : J ^ 2 = ⊥) (x : I → B) {v : I → B} (hv : ∀ i, v i ∈ J)
    (p : MvPolynomial I ℂ) : aeval (x-v) p = aeval x p - jac x p v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [jac]
  | add p q hp hq =>
    simp only [map_add,hp,hq,jac,add_mul,Finset.sum_add_distrib]
    abel
  | mul_X p i hp =>
    rw [map_mul,hp,aeval_X,Pi.sub_apply,map_mul,aeval_X,jac_mul,jac_X,aeval_X,
      sub_mul,mul_sub,mul_sub,mul_eq_zero_of_square hJ (jac_mem x p hv) (hv i)]
    ring

variable {K : Type} [Fintype K]

theorem clear_inverse [DecidableEq K] (a : I → ℂ) (P : K → MvPolynomial I ℂ)
    (h : Function.Surjective (fun v => fun k => PolynomialData.jac (P k) a v)) :
    ∃ (d : MvPolynomial I ℂ) (W : Matrix I K (MvPolynomial I ℂ)), aeval a d = 1 ∧
      ∀ k l, ∑ i, pderiv i (P k) * W i l = if k = l then d else 0 := by
  choose u hu using fun l : K => h (Pi.single l 1)
  let U : Matrix K I (MvPolynomial I ℂ) := Matrix.of fun k i => pderiv i (P k)
  let V : Matrix I K (MvPolynomial I ℂ) := Matrix.of fun i l => C (u l i)
  have hUV : (aeval a).mapMatrix (U * V) = 1 := by
    ext k l
    change aeval a ((U * V) k l) = _
    rw [Matrix.mul_apply,map_sum,Matrix.one_apply]
    simpa [U,V,PolynomialData.jac,Pi.single_apply] using congrFun (hu l) k
  refine ⟨(U*V).det,V * (U*V).adjugate,?_,?_⟩
  · rw [AlgHom.map_det,hUV,Matrix.det_one]
  · intro k l
    change (U * (V * (U*V).adjugate)) k l = _
    rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp

theorem selected_rows (x : I → B) (a : I → ℂ) (P : K → MvPolynomial I ℂ)
    (h : Function.Surjective (fun v => fun k => PolynomialData.jac (P k) a v))
    (hx : ∀ k, aeval x (P k) ∈ J) :
    ∃ (d : MvPolynomial I ℂ) (v : I → B), aeval a d = 1 ∧ (∀ i, v i ∈ J) ∧
      ∀ k, jac x (P k) v = aeval x d * aeval x (P k) := by
  classical
  obtain ⟨d,W,hd,hW⟩ := clear_inverse a P h
  refine ⟨d,(fun i => ∑ l, aeval x (W i l) * aeval x (P l)),hd,?_,?_⟩
  · exact fun _ => J.sum_mem fun l _ => J.mul_mem_left _ (hx l)
  · intro k
    simp only [jac,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← map_mul,← map_sum,hW]
    simp [ite_mul]

theorem patch_rows (hJ : J ^ 2 = ⊥) (x : I → B)
    (den p d : MvPolynomial I ℂ) (coeff P : K → MvPolynomial I ℂ)
    (hfactor : den * p = ∑ k, coeff k * P k)
    (hp : aeval x p ∈ J) (hP : ∀ k, aeval x (P k) ∈ J)
    {v : I → B} (hv : ∀ i, v i ∈ J)
    (h : ∀ k, jac x (P k) v = aeval x d * aeval x (P k)) :
    jac x p (aeval x den • v) = aeval x (den * d) * aeval x p := by
  have product (u q : MvPolynomial I ℂ) (hq : aeval x q ∈ J) :
      jac x (u*q) v = aeval x u * jac x q v := by
    rw [jac_mul,mul_eq_zero_of_square hJ hq (jac_mem x u hv),add_zero]
  rw [jac_smul,← product den p hp,hfactor,jac_sum]
  simp_rw [fun k => product (coeff k) _ (hP k),h]
  rw [mul_comm den d,map_mul,mul_assoc,← map_mul,hfactor,map_sum,Finset.mul_sum]
  simp only [map_mul,mul_left_comm]

variable {Y : Affine}

def multipliers (Y : Affine) (J : Ideal B) (x : Y.I → B) : Ideal (MvPolynomial Y.I ℂ) where
  carrier := {d | ∃ v : Y.I → B, (∀ i, v i ∈ J) ∧
    ∀ j, jac x (Y.eqn j) v = aeval x d * aeval x (Y.eqn j)}
  zero_mem' := by
    refine ⟨0,fun _ => J.zero_mem,fun j => ?_⟩
    rw [jac_zero,map_zero,zero_mul]
  add_mem' := by
    rintro d e ⟨v,hv,h⟩ ⟨w,hw,g⟩
    refine ⟨v+w,fun i => J.add_mem (hv i) (hw i),fun j => ?_⟩
    rw [jac_add,h,g,map_add,add_mul]
  smul_mem' := by
    rintro b d ⟨v,hv,h⟩
    refine ⟨aeval x b • v,fun i => J.mul_mem_left _ (hv i),fun j => ?_⟩
    rw [jac_smul,h,smul_eq_mul,map_mul,mul_assoc]

theorem equation_mem (hJ : J ^ 2 = ⊥) {x : Y.I → B} (hx : ∀ j, aeval x (Y.eqn j) ∈ J)
    (j : Y.J) : Y.eqn j ∈ multipliers Y J x := by
  refine ⟨0,fun _ => J.zero_mem,fun k => ?_⟩
  rw [jac_zero,mul_eq_zero_of_square hJ (hx j) (hx k)]

theorem nonvanishing (hJ : J ^ 2 = ⊥) {x : Y.I → B} (hx : ∀ j, aeval x (Y.eqn j) ∈ J)
    {n : ℕ} {a : Y.C} (s : StandardSmooth Y n a) :
    ∃ d ∈ multipliers Y J x, aeval a.val d ≠ 0 := by
  let q := s.eqs
  have hsur : Function.Surjective q.jacobian := by
    intro u
    obtain ⟨v,hv⟩ := s.invertible.surjective (0,u)
    exact ⟨v,congrArg Prod.snd hv⟩
  obtain ⟨d,v,hd,hv,h⟩ := selected_rows x a.val (fun k => Y.eqn (q.row k))
    hsur (fun k => hx (q.row k))
  refine ⟨q.den * d,⟨aeval x q.den • v,fun i => J.mul_mem_left _ (hv i),fun j => ?_⟩,?_⟩
  · exact patch_rows hJ x q.den (Y.eqn j) d (q.coeff j) _ (q.factor j)
      (hx j) (fun k => hx (q.row k)) hv h
  · rw [map_mul,hd,mul_one]
    exact q.nonzero

theorem spans {D : Ideal (MvPolynomial Y.I ℂ)} (hD : ∀ j, Y.eqn j ∈ D)
    (hn : ∀ a : Y.C, ∃ d ∈ D, aeval a.val d ≠ 0) : D = ⊤ := by
  apply Ideal.radical_eq_top.mp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.eq_top_iff_one]
  apply mem_vanishingIdeal_iff.mpr
  intro a ha
  have h := mem_zeroLocus_iff.mp ha
  obtain ⟨d,hd,hd'⟩ := hn ⟨a,fun j => h _ (hD j)⟩
  exact (hd' (h _ hd)).elim

theorem correction {n : ℕ} (hY : Smooth Y n) (hJ : J ^ 2 = ⊥)
    {x : Y.I → B} (hx : ∀ j, aeval x (Y.eqn j) ∈ J) :
    ∃ v : Y.I → B, (∀ i, v i ∈ J) ∧ ∀ j, aeval (x-v) (Y.eqn j) = 0 := by
  have h : multipliers Y J x = ⊤ :=
    spans (Y := Y) (equation_mem hJ hx) fun a => nonvanishing hJ hx (hY a).some
  obtain ⟨v,hv,g⟩ := (Ideal.eq_top_iff_one _).mp h
  refine ⟨v,hv,fun j => ?_⟩
  rw [taylor hJ x hv,g,map_one,one_mul,sub_self]

end AlgebraicSmooth

namespace Smooth

variable {X : Affine} {n : ℕ}

theorem liftPoint (h : Smooth X n) {B : Type} [CommRing B] [Algebra ℂ B]
    (J : Ideal B) (hJ : J ^ 2 = ⊥) :
    Function.Surjective (Affine.push (X := X) (Ideal.Quotient.mkₐ ℂ J)) := by
  intro a
  choose x hx using fun i => Ideal.Quotient.mkₐ_surjective ℂ J (a.val i)
  have eqns (j : X.J) : aeval x (X.eqn j) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ ℂ J (aeval x (X.eqn j)) = 0
    rw [comp_aeval_apply,funext hx]
    exact a.property j
  obtain ⟨v,hv,hp⟩ := AlgebraicSmooth.correction h hJ eqns
  refine ⟨⟨x-v,hp⟩,Subtype.ext (funext fun i => ?_)⟩
  change Ideal.Quotient.mkₐ ℂ J (x i - v i) = a.val i
  have h0 : Ideal.Quotient.mkₐ ℂ J (v i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hv i)
  rw [map_sub,h0,sub_zero,hx]

theorem formallySmooth (h : Smooth X n) : Algebra.FormallySmooth ℂ X.Coord := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ J hJ f
  obtain ⟨a,ha⟩ := h.liftPoint J hJ (Affine.push f X.universal)
  refine ⟨Affine.evaluate a,Affine.coord_ext ?_⟩
  rw [Affine.comp_evaluate,Affine.push_evaluate,ha]

theorem algebraic (h : Smooth X n) : Algebra.Smooth ℂ X.Coord :=
  ⟨h.formallySmooth,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end Smooth

end LeanK6.Divisibility.Algebraic
end
