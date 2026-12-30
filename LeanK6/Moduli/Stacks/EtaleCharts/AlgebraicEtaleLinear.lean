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

public import LeanK6.Moduli.Stacks.EtaleCharts.AlgebraicSmooth
public import LeanK6.Moduli.Stacks.EtaleCharts.Equations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial AlgebraicSmooth

namespace AlgebraicEtale

variable {I K : Type} [Fintype I] {B : Type} [CommRing B] [Algebra ℂ B]

theorem jac_sub (x : I → B) (p : MvPolynomial I ℂ) (v w : I → B) :
    jac x p (v-w) = jac x p v - jac x p w := by
  simp only [jac,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

def differential (P : K → MvPolynomial I ℂ) (x : I → B) (v : I → B) : K → B :=
  fun k => jac x (P k) v

theorem differential_sub (P : K → MvPolynomial I ℂ) (x v w : I → B) :
    differential P x (v-w) = differential P x v - differential P x w :=
  funext fun k => jac_sub x (P k) v w

theorem differential_add (P : K → MvPolynomial I ℂ) (x v w : I → B) :
    differential P x (v+w) = differential P x v + differential P x w :=
  funext fun k => jac_add x (P k) v w

theorem solve [Fintype K] (x : I → B) (a : I → ℂ) (P : K → MvPolynomial I ℂ)
    (h : Function.Surjective (differential P a))
    {J : Ideal B} (b : K → B) (hb : ∀ k, b k ∈ J) :
    ∃ (d : MvPolynomial I ℂ) (v : I → B), aeval a d = 1 ∧ (∀ i, v i ∈ J) ∧
      ∀ k, jac x (P k) v = aeval x d * b k := by
  classical
  obtain ⟨d,W,hd,hW⟩ := clear_inverse a P h
  refine ⟨d,(fun i => ∑ l, aeval x (W i l) * b l),hd,?_,?_⟩
  · exact fun _ => J.sum_mem fun l _ => J.mul_mem_left _ (hb l)
  · intro k
    simp only [jac,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,← map_mul,← map_sum,hW]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [hl.symm]
    · simp

theorem annihilator [Fintype K] (x : I → B) (a : I → ℂ) (P : K → MvPolynomial I ℂ)
    (h : Function.Injective (differential P a)) :
    ∃ d : MvPolynomial I ℂ, aeval a d = 1 ∧
      ∀ v, (∀ k, jac x (P k) v = 0) → ∀ i, aeval x d * v i = 0 := by
  classical
  let U : Matrix K I (MvPolynomial I ℂ) := Matrix.of fun k i => pderiv i (P k)
  have hinj : Function.Injective (U.map (aeval a)).mulVecLin := h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨V,hV⟩ := Matrix.toLin'.surjective g
  let W : Matrix I K (MvPolynomial I ℂ) := V.map C
  have hW : W.map (aeval a) = V := by
    ext i k
    simp [W]
  have hWU : (aeval a).mapMatrix (W * U) = 1 := by
    rw [AlgHom.mapMatrix_apply,Matrix.map_mul,hW]
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_one]
    change V.mulVecLin = g at hV
    rwa [hV]
  refine ⟨(W * U).det,by rw [AlgHom.map_det,hWU,Matrix.det_one],?_⟩
  intro v hv i
  have hz : (U.map (aeval x)).mulVec v = 0 := funext hv
  let M := (aeval x).mapMatrix (W * U)
  have hm : M.mulVec v = 0 := by
    rw [show M = _ from AlgHom.mapMatrix_apply _ _,Matrix.map_mul,
      ← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  have eq := congrArg M.adjugate.mulVec hm
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.mulVec_zero] at eq
  rw [AlgHom.map_det]
  exact congrFun eq i

variable {S T : Affine} {n m : ℕ} {a : S.C}

def extended (q : Equations S a) (p : K → MvPolynomial S.I ℂ) :
    q.K ⊕ K → MvPolynomial S.I ℂ :=
  Sum.elim (fun k => S.eqn (q.row k)) p

theorem full (s : StandardSmooth S n a) (p : K → MvPolynomial S.I ℂ)
    (h : Set.BijOn (differential p a.val) (S.tangent a) Set.univ) :
    Function.Bijective (differential (extended s.eqs p) a.val) := by
  constructor
  · intro u v huv
    have hu : u-v ∈ S.tangent a := by
      apply s.eqs.tangent.mpr
      funext k
      change jac a.val (S.eqn (s.eqs.row k)) (u-v) = 0
      rw [jac_sub,sub_eq_zero]
      exact congrFun huv (Sum.inl k)
    have hz : 0 ∈ S.tangent a := fun _ => jac_zero _ _
    apply sub_eq_zero.mp
    apply h.injOn hu hz
    rw [differential_sub]
    funext i
    rw [Pi.sub_apply,show differential p a.val 0 i = 0 from jac_zero _ _,sub_eq_zero]
    exact congrFun huv (Sum.inr i)
  · intro b
    obtain ⟨u,hu⟩ := s.invertible.surjective (0,b ∘ Sum.inl)
    obtain ⟨v,hv,he⟩ := h.surjOn
      (Set.mem_univ ((b ∘ Sum.inr) - differential p a.val u))
    refine ⟨v+u,?_⟩
    rw [differential_add]
    funext k
    cases k with
    | inl k =>
      change s.eqs.jacobian v k + s.eqs.jacobian u k = _
      rw [s.eqs.tangent.mp hv,show s.eqs.jacobian u = _ from congrArg Prod.snd hu]
      simp
    | inr k =>
      exact congrFun ((congrArg (· + differential p a.val u) he).trans
        (sub_add_cancel _ _)) k

theorem mixed {f : Regular S T} (hf : Etale f)
    (s : StandardSmooth S n a) (t : StandardSmooth T m (f.map a)) :
    Function.Bijective
      (differential (extended s.eqs (f.pol ∘ t.index)) a.val) :=
  full s _ (t.projection.comp (hf a))

theorem coordinates (s : StandardSmooth S n a) : Function.Bijective
    (differential (extended s.eqs (MvPolynomial.X ∘ s.index)) a.val) := by
  apply full s
  unfold differential
  simpa only [jac_X,Function.comp_def] using s.projection

end AlgebraicEtale

end LeanK6.Divisibility.Algebraic
end
