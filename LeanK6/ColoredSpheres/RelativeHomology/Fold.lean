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

public import LeanK6.ColoredSpheres.RelativeHomology.Peel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Tensoring a free bimodule word with the regular coefficients. The right enveloping
action fixes the order d*(u*a) without any commutativity hypothesis.
-/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]

abbrev Chains (n : ℕ) := Tens k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+1))

def merge (X : Type*) [AddCommGroup X] [Module k X] :
    B ⊗[k] (B ⊗[k] X) →ₗ[k] B ⊗[k] X :=
  ((LinearMap.mul' k B).rTensor X).comp (TensorProduct.assoc k B B X).symm.toLinearMap

theorem merge_apply {X : Type*} [AddCommGroup X] [Module k X] (a b : B) (x : X) :
    merge k B X (a ⊗ₜ[k] (b ⊗ₜ[k] x)) = (a*b) ⊗ₜ[k] x := by
  rw [merge,comp_apply,LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul,rTensor_tmul,mul'_apply]

def fold (n : ℕ) : B ⊗[k] Word k B (n+2) →ₗ[k] Payload k B (n+1) :=
  (merge k B (Payload k B n)).comp
    ((TensorProduct.leftComm k B B (Payload k B n)).toLinearMap.comp
      ((merge k B (B ⊗[k] Payload k B n)).comp
        ((((peel k B n).toLinearMap.lTensor B).lTensor B))))

variable {B}
theorem fold_apply (n : ℕ) (u a : B) (x : Payload k B n) (d : B) :
    fold k B n (u ⊗ₜ[k] ended k n a x d) = (d * (u*a)) ⊗ₜ[k] x := by
  let v := (peel k B n).symm (d ⊗ₜ[k] x)
  let f := ((peel k B n).toLinearMap.lTensor B).lTensor B
  have hf : f (u ⊗ₜ[k] (a ⊗ₜ[k] v)) = u ⊗ₜ[k] (a ⊗ₜ[k] (d ⊗ₜ[k] x)) := by
    rw [show f = ((peel k B n).toLinearMap.lTensor B).lTensor B from rfl,
        lTensor_tmul,lTensor_tmul,LinearEquiv.coe_coe]
    rw [show peel k B n v = d ⊗ₜ[k] x from LinearEquiv.apply_symm_apply _ _]
  change merge k B (Payload k B n)
    (TensorProduct.leftComm k B B (Payload k B n)
      (merge k B (B ⊗[k] Payload k B n) (f (u ⊗ₜ[k] (a ⊗ₜ[k] v))))) = _
  rw [hf,merge_apply,TensorProduct.leftComm_tmul,merge_apply]

theorem fold_balanced (n : ℕ) (u : B) (t : B ⊗[k] Bᵐᵒᵖ) (w : Word k B (n+2)) :
    fold k B n ((MulOpposite.op t • u) ⊗ₜ[k] w) = fold k B n (u ⊗ₜ[k] (t • w)) := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [MulOpposite.op_add,add_smul,add_tmul,tmul_add,map_add,ht,hs]
  | tmul a d =>
    obtain ⟨b,rfl⟩ := MulOpposite.op_surjective d
    induction w using ended_induction k n with
    | h₀ => simp
    | ha x y hx hy => simp only [smul_add,tmul_add,map_add,hx,hy]
    | hp u' x d' => rw [coeff_act,ended_action,fold_apply,fold_apply,mul_assoc,mul_assoc,mul_assoc]

variable (B)
def toPayload (n : ℕ) : Chains k B (n+1) →ₗ[k] Payload k B (n+1) :=
  (bal k _ _ _).liftQ (fold k B n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,t,x,rfl⟩
    rw [SetLike.mem_coe,mem_ker,map_sub,fold_balanced,sub_self])

variable {B}
theorem toPayload_apply (n : ℕ) (u a : B) (x : Payload k B n) (d : B) :
    toPayload k B n ((bal k _ _ _).mkQ (u ⊗ₜ[k] ended k n a x d)) =
      (d * (u*a)) ⊗ₜ[k] x := fold_apply k n u a x d

theorem reduce (n : ℕ) (u a : B) (x : Payload k B n) (d : B) :
    (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+2))).mkQ (u ⊗ₜ[k] ended k n a x d) =
      (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+2))).mkQ ((d*(u*a)) ⊗ₜ[k] ended k n 1 x 1) := by
  let w := ended k n 1 x 1
  let t := a ⊗ₜ[k] MulOpposite.op d
  have h :
      (bal k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+2))).mkQ ((MulOpposite.op t • u) ⊗ₜ[k] w) =
      (bal k _ _ _).mkQ (u ⊗ₜ[k] (t • w)) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨u,t,w,rfl⟩)
  dsimp only [t,w] at h
  rw [coeff_act,ended_action,mul_one,one_mul] at h
  exact h.symm

end LeanK6.PeriodMaps.Unpack

