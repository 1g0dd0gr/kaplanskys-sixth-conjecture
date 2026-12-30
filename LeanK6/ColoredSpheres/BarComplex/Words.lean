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

public import LeanK6.ColoredSpheres.BarComplex.Augment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# The ordinary bar resolution of an associative algebra

The terms below are iterated tensor powers, with the two end actions of the algebra.
The augmented differential multiplies adjacent factors with alternating signs,
expressed recursively. Multiplying by the unit in the extra slot is a contracting
homotopy over the field. No exactness, flatness or splitting is assumed of the
complex.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v w

structure Bi (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] where
  V : Type w
  [add : AddCommGroup V]
  [mod : Module k V]
  L : B →ₐ[k] Module.End k V
  R : Bᵐᵒᵖ →ₐ[k] Module.End k V
  comm : ∀ a b, Commute (L a) (R b)

attribute [instance] Bi.add Bi.mod

variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]

def Bi.action (X : Bi k B) : B ⊗[k] Bᵐᵒᵖ →ₐ[k] Module.End k X.V :=
  Algebra.TensorProduct.lift X.L X.R X.comm

instance Bi.env (X : Bi k B) : Module (B ⊗[k] Bᵐᵒᵖ) X.V :=
  Module.compHom X.V X.action.toRingHom

theorem Bi.act (X : Bi k B) (a : B) (b : Bᵐᵒᵖ) (x : X.V) :
    (a ⊗ₜ[k] b) • x = X.L a (X.R b x) := by
  change X.action (a ⊗ₜ[k] b) x = _
  rw [Bi.action,Algebra.TensorProduct.lift_tmul,mul_apply_eq_comp]

instance Bi.tower (X : Bi k B) : IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) X.V :=
  IsScalarTower.of_algebraMap_smul (A := B ⊗[k] Bᵐᵒᵖ) fun c x => by
    change X.action (algebraMap k (B ⊗[k] Bᵐᵒᵖ) c) x = _
    rw [AlgHom.commutes]
    rfl

theorem Bi.swap (X : Bi k B) (a : B) (b : Bᵐᵒᵖ) (x : X.V) :
    X.L a (X.R b x) = X.R b (X.L a x) := LinearMap.congr_fun (X.comm a b).eq x

abbrev regular (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] : Bi.{u,v,v} k B where
  V := B
  L := Algebra.lmul k B
  R := {
    toFun := fun b => LinearMap.mulRight k b.unop
    map_zero' := by ext x; exact mul_zero x
    map_one' := by ext x; exact mul_one x
    map_add' := by intro a b; ext x; exact mul_add x _ _
    map_mul' := by intro a b; ext x; exact (mul_assoc x _ _).symm
    commutes' := by
      intro c
      ext x
      change x * algebraMap k B c = c • x
      rw [Algebra.smul_def,Algebra.commutes] }
  comm := by
    intro a b
    change _ * _ = _ * _
    ext x
    exact (mul_assoc a x b.unop).symm

abbrev prepend (X : Bi k B) : Bi k B where
  V := B ⊗[k] X.V
  L := (Module.End.rTensorAlgHom k B X.V).comp (Algebra.lmul k B)
  R := (Module.End.lTensorAlgHom k X.V B).comp X.R
  comm := by
    intro a b
    change _ * _ = _ * _
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change ((Algebra.lmul k B a).rTensor X.V) ((X.R b).lTensor B (x ⊗ₜ[k] y)) =
        (X.R b).lTensor B ((Algebra.lmul k B a).rTensor X.V (x ⊗ₜ[k] y))
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

abbrev term (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] :
    ℕ → Bi.{u,v,v} k B := Nat.rec (regular k B) (fun _ X => prepend X)

theorem term_left (n : ℕ) (a c : B) (x : (term k B n).V) :
    (term k B (n+1)).L a (c ⊗ₜ[k] x) = (a*c) ⊗ₜ[k] x :=
  LinearMap.rTensor_tmul _ (Algebra.lmul k B a) _ _

theorem term_right (n : ℕ) (b : Bᵐᵒᵖ) (c : B) (x : (term k B n).V) :
    (term k B (n+1)).R b (c ⊗ₜ[k] x) = c ⊗ₜ[k] (term k B n).R b x :=
  LinearMap.lTensor_tmul _ ((term k B n).R b) _ _


/-- First face of the augmented bar differential. -/
def headFace (X : Bi k B) : (prepend X).V →ₗ[k] X.V :=
  TensorProduct.lift X.L.toLinearMap

def raw (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] :
    ∀ n, (term k B (n+1)).V →ₗ[k] (term k B n).V
  | 0 => headFace (term k B 0)
  | n+1 => headFace (term k B (n+1)) -
    ((raw k B n).lTensor B : (prepend (term k B (n+1))).V →ₗ[k] (term k B (n+1)).V)

theorem raw_zero (a b : B) : raw k B 0 (a ⊗ₜ[k] b) = a*b := by
  change TensorProduct.lift (Algebra.lmul k B).toLinearMap (a ⊗ₜ[k] b) = _
  rw [TensorProduct.lift.tmul]
  rfl

theorem raw_succ (n : ℕ) (a : B) (z : (term k B (n+1)).V) :
    raw k B (n+1) (a ⊗ₜ[k] z) =
    (term k B (n+1)).L a z - (a ⊗ₜ[k] raw k B n z : (term k B (n+1)).V) := by
  change TensorProduct.lift (term k B (n+1)).L.toLinearMap (a ⊗ₜ[k] z) -
    ((raw k B n).lTensor B (a ⊗ₜ[k] z) : (term k B (n+1)).V) = _
  rw [TensorProduct.lift.tmul,LinearMap.lTensor_tmul]
  rfl

theorem raw_left (n : ℕ) (a : B) (z : (term k B (n+1)).V) :
    raw k B n ((term k B (n+1)).L a z) =
    (term k B n).L a (raw k B n z) := by
  change B ⊗[k] (term k B n).V at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b y =>
    rw [term_left]
    cases n with
    | zero => rw [raw_zero,raw_zero]; exact mul_assoc a b (y : B)
    | succ m =>
      rw [raw_succ,raw_succ,map_sub,term_left,map_mul,mul_apply_eq_comp]

theorem raw_right (n : ℕ) (b : Bᵐᵒᵖ) (z : (term k B (n+1)).V) :
    raw k B n ((term k B (n+1)).R b z) =
    (term k B n).R b (raw k B n z) := by
  induction n with
  | zero =>
    change B ⊗[k] B at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a c =>
      rw [term_right,raw_zero,raw_zero]
      exact (mul_assoc a c b.unop).symm
  | succ m ih =>
    change B ⊗[k] (term k B (m+1)).V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a y =>
      rw [term_right,raw_succ,raw_succ,map_sub,term_right,ih,Bi.swap]


def Word (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] (n : ℕ) : Type v :=
  (term k B n).V

instance (n : ℕ) : AddCommGroup (Word k B n) := (term k B n).add
instance (n : ℕ) : Module k (Word k B n) := (term k B n).mod
instance (n : ℕ) : Module (B ⊗[k] Bᵐᵒᵖ) (Word k B n) := (term k B n).env
instance (n : ℕ) : IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (Word k B n) := (term k B n).tower

/-- The differential is linear over the enveloping algebra. -/
def differential (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] (n : ℕ) :
    Word k B (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] Word k B n where
  toFun := raw k B n
  map_add' := map_add (raw k B n)
  map_smul' t x := by
    change raw k B n (t • x) = t • (raw k B n x : Word k B n)
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (raw k B n) (zero_smul (B ⊗[k] Bᵐᵒᵖ) x)).trans
        ((map_zero _).trans (zero_smul (B ⊗[k] Bᵐᵒᵖ) (raw k B n x : Word k B n)).symm)
    | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
    | tmul a b =>
      exact (congrArg (raw k B n) ((term k B (n+1)).act a b x)).trans
        ((raw_left n a _).trans ((congrArg ((term k B n).L a) (raw_right n b _)).trans
          ((term k B n).act a b _).symm))

theorem double_zero (n : ℕ) (x : (term k B (n+2)).V) :
    raw k B n (raw k B (n+1) x) = 0 := by
  induction n with
  | zero =>
    change B ⊗[k] (term k B 1).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul a x =>
      rw [raw_succ,map_sub,raw_left,raw_zero]
      exact sub_self (a * raw k B 0 x)
  | succ n ih =>
    change B ⊗[k] (term k B (n+2)).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | tmul a x => rw [raw_succ,map_sub,raw_left,raw_succ,ih,tmul_zero,sub_zero,sub_self]

/-- The field-linear contraction. -/
theorem contraction (n : ℕ) (x : (term k B (n+1)).V) :
    raw k B (n+1) ((1 : B) ⊗ₜ[k] x) = x - ((1 : B) ⊗ₜ[k] raw k B n x) := by
  rw [raw_succ,map_one,one_apply_eq_self]

theorem exact_term (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] (n : ℕ) :
    LinearMap.range (differential k B (n+1)) = LinearMap.ker (differential k B n) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact double_zero n x
  · intro x hx
    change raw k B n x = 0 at hx
    change (term k B (n+1)).V at x
    refine ⟨(1:B) ⊗ₜ[k] x, ?_⟩
    change raw k B (n+1) ((1:B) ⊗ₜ[k] x) = x
    rw [contraction,hx,tmul_zero,sub_zero]

theorem aug_onto (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B] :
    Function.Surjective (differential k B 0) := by
  intro x
  exact ⟨(1:B) ⊗ₜ[k] (x:B), (raw_zero (k := k) (1:B) (x:B)).trans (one_mul _)⟩

end LeanK6.ColoredSpheres.Bar

