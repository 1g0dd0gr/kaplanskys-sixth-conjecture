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

public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

/-!
# Closure of left-left Yetter–Drinfeld matrices under tensor products

The two coefficient rows are H-valued functions on the fixed Hopf basis.
For each pair of vector-space indices the compatibility condition is
L * id = id * R, where * denotes convolution. The rows of the tensor
product are exactly the ordered convolutions of the rows.
-/

noncomputable section
namespace LeanK6.Power.Half.CompatibleActionCoaction
open Module LeanK6.GroundField
open scoped Kronecker

universe u v
variable {K : Type u} {H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι]
  (b : Basis ι K H) {t : Table ι} {x : Slot ι → K}
  {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def conv (x : Slot ι → K) (f g : ι → H) : ι → H :=
  fun i => ∑ j, ∑ k, comul x i j k • (f j * g k)

private theorem swap (P : ι → ι → ι → ι → H) :
    (∑ i, ∑ j, ∑ k, ∑ l, P i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, P i j k l := by
  have h : (∑ u : ι × ι, ∑ v : ι × ι, P u.1 u.2 v.1 v.2) =
      ∑ v : ι × ι, ∑ u : ι × ι, P u.1 u.2 v.1 v.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem conv_assoc [DecidableEq ι] (hx : Valid t x) (f g l : ι → H) :
    conv x (conv x f g) l = conv x f (conv x g l) := by
  funext i
  simp only [conv,Finset.sum_mul,smul_mul_assoc,Finset.mul_sum,mul_smul_comm,
    Finset.smul_sum,smul_smul,mul_assoc]
  conv_lhs => rw [Finset.sum_comm,swap]
  conv_rhs => enter [2,a]; rw [Finset.sum_comm]; enter [2,c]; rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hx.2.2.2.2.1]

def left (R : Action t K V) (A : Coaction x V) (i j : V) : ι → H :=
  fun a => ∑ g, (A.mat g * R.mat a) i j • b g

def right (R : Action t K V) (A : Coaction x V) (i j : V) : ι → H :=
  fun a => ∑ g, (R.mat a * A.mat g) i j • b g

theorem conv_iff (hb : Fits b t) (R : Action t K V) (A : Coaction x V) :
    CompatibleActionCoaction R A ↔ ∀ i j, conv x (left b R A i j) b = conv x b (right b R A i j) := by
  have lhs (h r : ι) (i j : V) :
      b.coord r (conv x (left b R A i j) b h) =
      (∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff g c r : K)) •
        (A.mat g * R.mat a)) i j := by
    simp only [conv,left,Finset.sum_mul,smul_mul_assoc,map_sum,Finset.smul_sum,
      map_smul,smul_eq_mul,hb.2,Matrix.sum_apply,Matrix.smul_apply]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  have rhs (h r : ι) (i j : V) :
      b.coord r (conv x b (right b R A i j) h) =
      (∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff a g r : K)) •
        (R.mat c * A.mat g)) i j := by
    simp only [conv,right,Finset.mul_sum,mul_smul_comm,map_sum,Finset.smul_sum,
      map_smul,smul_eq_mul,hb.2,Matrix.sum_apply,Matrix.smul_apply]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    ring
  constructor
  · intro h i j
    funext k
    apply b.repr.injective
    ext r
    exact (lhs k r i j).trans ((congrArg (fun M : Matrix V V K => M i j)
      (h k r)).trans (rhs k r i j).symm)
  · intro h k r
    ext i j
    rw [← lhs,← rhs,h]

private theorem rotate (P : ι → ι → ι → ι → ι → H) :
    (∑ e, ∑ a, ∑ c, ∑ p, ∑ q, P e a c p q) =
      ∑ a, ∑ c, ∑ p, ∑ q, ∑ e, P e a c p q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

private theorem conv_decomp (hb : Fits b t) (f g : ι → ι → K) (h : ι) :
    conv x (fun a => ∑ p, f a p • b p) (fun c => ∑ q, g c q • b q) h =
    ∑ a, ∑ c, ∑ p, ∑ q, ∑ e, (comul x h a c * (f a p * (g c q * (t.mulCoeff p q e : K)))) • b e := by
  have decomp (p q : ι) : b p * b q = ∑ e, (t.mulCoeff p q e : K) • b e := by
    simp only [← hb.2]
    exact (b.sum_repr _).symm
  simp only [conv,Finset.sum_mul,smul_mul_assoc]
  simp only [Finset.mul_sum,mul_smul_comm,Finset.smul_sum,decomp,smul_smul]

omit [DecidableEq V] [DecidableEq W] in
private theorem prod_combine (A P : ι → Matrix V V K) (B Q : ι → Matrix W W K) (f g : ι → ι → K) :
    combine A B f * combine P Q g =
      ∑ a, ∑ c, ∑ p, ∑ q, (f a c * g p q) • ((A a * P p) ⊗ₖ (B c * Q q)) := by
  simp only [combine_apply,Matrix.sum_mul,Matrix.smul_mul]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul,Matrix.mul_kronecker_mul]

variable [DecidableEq ι]
theorem left_tensor (hb : Fits b t) (hx : Valid t x)
    (R : Action t K V) (A : Coaction x V) (S : Action t K W) (B : Coaction x W)
    (i j : V) (k l : W) :
    left b (R.tensor hx S) (A.tensor hx B) (i,k) (j,l) =
      conv x (left b R A i j) (left b S B k l) := by
  funext h
  rw [show left b (R.tensor hx S) (A.tensor hx B) (i,k) (j,l) h =
    ∑ e, (combine A.mat B.mat (fun p q => (t.mulCoeff p q e : K)) *
            combine R.mat S.mat (comul x h)) (i,k) (j,l) • b e from rfl]
  unfold left
  rw [conv_decomp b hb]
  simp only [prod_combine,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,Finset.sum_smul]
  conv_lhs => rw [rotate,swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun e _ => ?_
  congr 1
  ring

theorem right_tensor (hb : Fits b t) (hx : Valid t x)
    (R : Action t K V) (A : Coaction x V) (S : Action t K W) (B : Coaction x W)
    (i j : V) (k l : W) :
    right b (R.tensor hx S) (A.tensor hx B) (i,k) (j,l) =
      conv x (right b R A i j) (right b S B k l) := by
  funext h
  rw [show right b (R.tensor hx S) (A.tensor hx B) (i,k) (j,l) h =
    ∑ e, (combine R.mat S.mat (comul x h) *
            combine A.mat B.mat (fun p q => (t.mulCoeff p q e : K))) (i,k) (j,l) • b e from rfl]
  unfold right
  rw [conv_decomp b hb]
  simp only [prod_combine,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,Finset.sum_smul]
  conv_lhs => rw [rotate]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun e _ => ?_
  congr 1
  ring

theorem tensor (hb : Fits b t) (hx : Valid t x)
    {R : Action t K V} {A : Coaction x V} {S : Action t K W} {B : Coaction x W}
    (hR : CompatibleActionCoaction R A) (hS : CompatibleActionCoaction S B) :
    CompatibleActionCoaction (R.tensor hx S) (A.tensor hx B) := by
  rw [conv_iff b hb] at hR hS ⊢
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [left_tensor b hb,right_tensor b hb,conv_assoc hx,hS,← conv_assoc hx,hR,conv_assoc hx]

private theorem conv_unit (hx : Valid t x) (f : ι → H) :
    conv x (fun a => counit x a • (1:H)) f = f ∧
    conv x f (fun a => counit x a • (1:H)) = f := by
  constructor
  · funext i
    simp only [conv,smul_mul_assoc,one_mul,smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul,hx.2.2.2.2.2.1,ite_smul]
  · funext i
    simp only [conv,mul_smul_comm,mul_one,smul_smul]
    simp [← Finset.sum_smul,hx.2.2.2.2.2.2.1,ite_smul]

theorem empty (hb : Fits b t) (hx : Valid t x) :
    CompatibleActionCoaction (ActWord.empty.{u,v} hx).data (CoWord.empty.{u,v} hx).data := by
  let R : Action t K PUnit.{v+1} := (ActWord.empty.{u,v} hx).data
  let A : Coaction x PUnit.{v+1} := (CoWord.empty.{u,v} hx).data
  change CompatibleActionCoaction R A
  rw [conv_iff b hb]
  intro i j
  have hl : left b R A i j = fun a => counit x a • (1:H) := by
    funext a
    have e : ∑ g, (t.unitCoeff g : K) • b g = 1 := by
      simp only [← hb.1]
      exact b.sum_repr _
    change (∑ g, (((t.unitCoeff g : K) • (1 : Matrix PUnit.{v+1} PUnit.{v+1} K)) *
      (counit x a • 1)) i j • b g) = counit x a • (1:H)
    simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply,
      ite_true, smul_eq_mul, mul_one]
    conv_rhs => rw [← e,Finset.smul_sum]
    simp only [smul_smul]
  have hr : right b R A i j = left b R A i j := by
    funext a
    change (∑ g, ((counit x a • (1 : Matrix PUnit.{v+1} PUnit.{v+1} K)) *
      ((t.unitCoeff g : K) • 1)) i j • b g) =
      ∑ g, (((t.unitCoeff g : K) • (1 : Matrix PUnit.{v+1} PUnit.{v+1} K)) *
        (counit x a • 1)) i j • b g
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_comm]
  rw [hr,hl,(conv_unit hx b).1,(conv_unit hx b).2]

end LeanK6.Power.Half.CompatibleActionCoaction

namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField
universe v u

variable {K : Type u} {H ι : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] {b : Basis ι K H} {t : Table ι} {x : Slot ι → K}

structure Letter (t : Table ι) (x : Slot ι → K) where
  V : Type v
  [fin : Fintype V]
  [dec : DecidableEq V]
  R : Action t K V
  A : Coaction x V
  compatible : CompatibleActionCoaction R A

attribute [instance] Letter.fin Letter.dec

namespace Letter
variable [DecidableEq ι]
  (b : Basis ι K H)

def tensor (hb : Fits b t) (hx : Valid t x)
    (U W : Letter.{v} t x) : Letter.{v} t x where
  V := U.V × W.V
  R := U.R.tensor hx W.R
  A := U.A.tensor hx W.A
  compatible := CompatibleActionCoaction.tensor b hb hx U.compatible W.compatible

def empty (hb : Fits b t) (hx : Valid t x) : Letter.{v} t x where
  V := PUnit
  R := (ActWord.empty hx).data
  A := (CoWord.empty hx).data
  compatible := CompatibleActionCoaction.empty b hb hx

def word (hb : Fits b t) (hx : Valid t x) : List (Letter.{v} t x) → Letter.{v} t x
  | [] => empty b hb hx
  | U :: us => tensor b hb hx U (word hb hx us)

end Letter
end LeanK6.Power.Half.Double
