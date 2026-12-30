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

public import LeanK6.Moduli.Stacks.EtaleCharts.AlgebraicEtaleLinear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial AlgebraicSmooth

namespace AlgebraicEtale

variable {S T : Affine} {n m : ℕ} {f : Regular S T}
variable {B : Type} [CommRing B] [Algebra ℂ B] {J : Ideal B}

def Tangent (x : S.Pt B) (v : S.I → B) : Prop :=
  ∀ j, jac x.val (S.eqn j) v = 0

theorem Tangent.smul {x : S.Pt B} {v : S.I → B} (hv : Tangent x v) (b : B) :
    Tangent x (b • v) := by
  intro j
  rw [jac_smul,hv j,mul_zero]

theorem Tangent.sub {x : S.Pt B} {v w : S.I → B} (hv : Tangent x v) (hw : Tangent x w) :
    Tangent x (v-w) := by
  intro j
  rw [jac_sub,hv j,hw j,sub_zero]

theorem difference (hJ : J ^ 2 = ⊥) {x y : S.Pt B} (hxy : ∀ i, x.val i - y.val i ∈ J) :
    Tangent x (x.val - y.val) := by
  intro j
  have h := taylor (v := x.val - y.val) hJ x.val hxy (S.eqn j)
  rw [sub_sub_cancel,x.property,y.property,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h
  exact h

theorem translate (hJ : J ^ 2 = ⊥) (x : S.Pt B) {v : S.I → B}
    (hv : ∀ i, v i ∈ J) (h : Tangent x v) : x.val - v ∈ S.locus B := by
  intro j
  rw [taylor hJ _ hv,x.property,h j,sub_zero]

theorem Tangent.map (hJ : J ^ 2 = ⊥) (f : Regular S T) {x : S.Pt B} {v : S.I → B}
    (hv : ∀ i, v i ∈ J) (h : Tangent x v) :
    Tangent (f.app x) (differential f.pol x.val v) := by
  let y : S.Pt B := ⟨_,translate hJ x hv h⟩
  have eq : differential f.pol x.val v = (f.app x).val - (f.app y).val := by
    funext i
    change jac x.val (f.pol i) v = aeval x.val (f.pol i) - aeval (x.val-v) (f.pol i)
    rw [taylor hJ _ hv,sub_sub_cancel]
  rw [eq]
  apply difference hJ
  intro i
  change ((f.app x).val - (f.app y).val) i ∈ J
  rw [← eq]
  exact jac_mem x.val (f.pol i) hv

theorem tangent_rows {a : S.C} (q : Equations S a) (x : S.Pt B) (v : S.I → B)
    (h : ∀ k, jac x.val (S.eqn (q.row k)) v = 0) :
    Tangent x (aeval x.val q.den • v) := by
  intro j
  have e := congrArg (fun p => jac x.val p v) (q.factor j)
  rw [jac_mul,x.property,zero_mul,add_zero,jac_sum] at e
  rw [jac_smul,e]
  apply Finset.sum_eq_zero
  intro k _
  rw [jac_mul,x.property,h k,mul_zero,zero_mul,add_zero]

def kernelIdeal (x : S.Pt B) (v : S.I → B) : Ideal (MvPolynomial S.I ℂ) where
  carrier := {d | ∀ i, aeval x.val d * v i = 0}
  zero_mem' := by
    intro i
    rw [map_zero,zero_mul]
  add_mem' := by
    intro d e hd he i
    rw [map_add,add_mul,hd i,he i,add_zero]
  smul_mem' := by
    intro b d hd i
    rw [smul_eq_mul,map_mul,mul_assoc,hd i,mul_zero]

theorem tangent_injective (hf : Etale f) (x : S.Pt B) (v : S.I → B)
    (hv : Tangent x v) (he : ∀ i, jac x.val (f.pol i) v = 0) : v = 0 := by
  let P := Sum.elim S.eqn f.pol
  have hinj (a : S.C) : Function.Injective (differential P a.val) := by
    intro u w hw
    have ht : u-w ∈ S.tangent a := by
      intro j
      change jac a.val (S.eqn j) (u-w) = 0
      rw [jac_sub,sub_eq_zero]
      exact congrFun hw (Sum.inl j)
    apply sub_eq_zero.mp
    apply (hf a).injOn ht (show 0 ∈ S.tangent a from fun _ => jac_zero _ _)
    funext i
    change jac a.val (f.pol i) (u-w) = jac a.val (f.pol i) 0
    rw [jac_sub,jac_zero,sub_eq_zero]
    exact congrFun hw (Sum.inr i)
  have htop : kernelIdeal x v = ⊤ := by
    apply spans (Y := S)
    · intro j i
      rw [x.property,zero_mul]
    · intro a
      obtain ⟨d,hd,h⟩ := annihilator x.val a.val P (hinj a)
      exact ⟨d,h v (Sum.rec hv he),hd.symm ▸ one_ne_zero⟩
  have h : ∀ i, aeval x.val (1 : MvPolynomial S.I ℂ) * v i = 0 :=
    (Ideal.eq_top_iff_one _).mp htop
  exact funext fun i => by simpa using h i

def liftIdeal (f : Regular S T) (J : Ideal B) (x : S.Pt B) (w : T.I → B) :
    Ideal (MvPolynomial S.I ℂ) where
  carrier := {d | ∃ v : S.I → B, (∀ i, v i ∈ J) ∧ Tangent x v ∧
    ∀ i, jac x.val (f.pol i) v = aeval x.val d * w i}
  zero_mem' := by
    refine ⟨0,fun _ => J.zero_mem,fun _ => jac_zero _ _,fun i => ?_⟩
    rw [jac_zero,map_zero,zero_mul]
  add_mem' := by
    rintro d e ⟨u,hu,tu,he⟩ ⟨v,hv,tv,hv'⟩
    refine ⟨u+v,fun i => J.add_mem (hu i) (hv i),?_,fun i => ?_⟩
    · intro j
      rw [jac_add,tu j,tv j,add_zero]
    · rw [jac_add,he,hv',map_add,add_mul]
  smul_mem' := by
    rintro b d ⟨v,hv,tv,he⟩
    refine ⟨aeval x.val b • v,fun i => J.mul_mem_left _ (hv i),tv.smul _,fun i => ?_⟩
    rw [jac_smul,he,smul_eq_mul,map_mul,mul_assoc]

theorem local_solution (hf : Etale f) {a : S.C}
    (s : StandardSmooth S n a) (t : StandardSmooth T m (f.map a))
    (hJ : J ^ 2 = ⊥) (x : S.Pt B) (w : T.I → B) (hw : ∀ i, w i ∈ J)
    (ht : Tangent (f.app x) w) :
    ∃ d ∈ liftIdeal f J x w, aeval a.val d ≠ 0 := by
  let b : s.eqs.K ⊕ Fin m → B := Sum.elim 0 (w ∘ t.index)
  have hb : ∀ k, b k ∈ J := Sum.rec (fun _ => J.zero_mem) (fun _ => hw _)
  obtain ⟨d,v,hd,hv,he⟩ := solve x.val a.val _ (mixed hf s t).surjective b hb
  let c := aeval x.val s.eqs.den
  have hv' (i) : (c • v) i ∈ J := J.mul_mem_left _ (hv i)
  have tv : Tangent x (c • v) := by
    apply tangent_rows
    intro k
    exact (he (Sum.inl k)).trans (mul_zero _)
  let r := differential f.pol x.val (c • v) - (c * aeval x.val d) • w
  have tr : Tangent (f.app x) r := (tv.map hJ f hv').sub (ht.smul _)
  obtain ⟨e,he',hu⟩ := annihilator (f.app x).val (f.map a).val _ (coordinates t).injective
  have hkill : ∀ i, aeval (f.app x).val e * r i = 0 := by
    apply hu
    rintro (k|i)
    · exact tr _
    · change jac (f.app x).val (MvPolynomial.X (t.index i)) r = 0
      rw [jac_X]
      change jac x.val (f.pol (t.index i)) (c • v) - c * aeval x.val d * w (t.index i) = 0
      have h : jac x.val (f.pol (t.index i)) v = aeval x.val d * w (t.index i) := he (Sum.inr i)
      rw [jac_smul,h,mul_assoc,sub_self]
  let l := aeval (f.app x).val e
  refine ⟨aeval f.pol e * (s.eqs.den * d),
    ⟨l • (c • v),fun i => J.mul_mem_left _ (hv' i),tv.smul _,fun i => ?_⟩,?_⟩
  · rw [jac_smul,map_mul,comp_aeval_apply,map_mul,mul_assoc]
    have h : l * (jac x.val (f.pol i) (c • v) - c * aeval x.val d * w i) = 0 := hkill i
    rw [mul_sub,sub_eq_zero] at h
    exact h
  · rw [map_mul,comp_aeval_apply,map_mul,hd,mul_one]
    exact mul_ne_zero (he'.trans_ne one_ne_zero) s.eqs.nonzero

theorem tangent_surjective (hf : Etale f) (hs : Smooth S n) (ht : Smooth T m)
    (hJ : J ^ 2 = ⊥) (x : S.Pt B) (w : T.I → B) (hw : ∀ i, w i ∈ J)
    (tw : Tangent (f.app x) w) :
    ∃ v : S.I → B, (∀ i, v i ∈ J) ∧ Tangent x v ∧ differential f.pol x.val v = w := by
  have htop : liftIdeal f J x w = ⊤ := by
    apply spans (Y := S)
    · intro j
      refine ⟨0,fun _ => J.zero_mem,fun _ => jac_zero _ _,fun i => ?_⟩
      rw [jac_zero,x.property,zero_mul]
    · exact fun a => local_solution hf (hs a).some (ht _).some hJ x w hw tw
  obtain ⟨v,hv,tv,he⟩ := (Ideal.eq_top_iff_one _).mp htop
  refine ⟨v,hv,tv,funext fun i => ?_⟩
  simpa only [differential,map_one,one_mul] using he i

end AlgebraicEtale

end LeanK6.Divisibility.Algebraic
end
