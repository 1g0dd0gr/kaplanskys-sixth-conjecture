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

public import LeanK6.ColoredSpheres.BarComplex.Tail

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# B ⊗ₖ R^⊗n ⊗ₖ B with its two outer B-actions

The augmentation target is the relative tensor product B ⊗ᵣ B. No freeness is used for
defining or comparing the complexes.
-/
noncomputable section
open Module TensorProduct
namespace LeanK6.ColoredSpheres.Bar
universe u v

variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable (k) in
def overBase {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (g : B →ₐ[R] Module.End R M) : B →ₐ[k] Module.End k M where
  toFun b := (g b).restrictScalars k
  map_add' x y := by rw [map_add];rfl
  map_mul' x y := by rw [map_mul];rfl
  map_zero' := by rw [map_zero];rfl
  map_one' := by rw [map_one];rfl
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k R B,AlgHom.commutes]
    apply LinearMap.ext
    intro x
    exact IsScalarTower.algebraMap_smul R c x

variable (R B) in
def rightRegular : Bᵐᵒᵖ →ₐ[R] Module.End R B where
  toFun := fun b => LinearMap.mulRight R b.unop
  map_zero' := by ext x;exact mul_zero x
  map_one' := by ext x;exact mul_one x
  map_add' := by intro a b;ext x;exact mul_add x _ _
  map_mul' := by intro a b;ext x;exact (mul_assoc x _ _).symm
  commutes' := by
    intro c
    ext x
    change x * algebraMap R B c = c • x
    rw [Algebra.smul_def,Algebra.commutes]

variable (k R B) in
abbrev baseRel : Bi k B where
  V := B ⊗[R] B
  L := overBase k ((Module.End.rTensorAlgHom R B B).comp (Algebra.lmul R B))
  R := overBase k ((Module.End.lTensorAlgHom R B B).comp (rightRegular R B))
  comm := by
    intro a b
    change _ * _ = _ * _
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      change (LinearMap.mulLeft R a).rTensor B
          ((LinearMap.mulRight R b.unop).lTensor B (x ⊗ₜ[R] y)) =
        (LinearMap.mulRight R b.unop).lTensor B
          ((LinearMap.mulLeft R a).rTensor B (x ⊗ₜ[R] y))
      rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]

abbrev ends (X : Strip k R B) : Bi k B where
  V := B ⊗[k] X.V
  L := (Module.End.rTensorAlgHom k B X.V).comp (Algebra.lmul k B)
  R := (Module.End.lTensorAlgHom k X.V B).comp X.Rg
  comm := by
    intro a b
    change _ * _ = _ * _
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      change ((Algebra.lmul k B a).rTensor X.V) ((X.Rg b).lTensor B (x ⊗ₜ[k] y)) =
        (X.Rg b).lTensor B ((Algebra.lmul k B a).rTensor X.V (x ⊗ₜ[k] y))
      rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

variable (k R B) in
abbrev rel : ℕ → Bi.{u,v,v} k B :=
  fun j => Nat.casesOn (motive := fun _ => Bi.{u,v,v} k B) j (baseRel k R B) (fun n => ends (tail k R B n))

theorem rel_left (n : ℕ) (a c : B) (x : (tail k R B n).V) :
    (rel k R B (n+1)).L a (c ⊗ₜ[k] x) = (a*c) ⊗ₜ[k] x :=
  LinearMap.rTensor_tmul _ (Algebra.lmul k B a) _ _

theorem rel_right (n : ℕ) (b : Bᵐᵒᵖ) (c : B) (x : (tail k R B n).V) :
    (rel k R B (n+1)).R b (c ⊗ₜ[k] x) = c ⊗ₜ[k] (tail k R B n).Rg b x :=
  LinearMap.lTensor_tmul _ ((tail k R B n).Rg b) _ _

variable (k R B) in
def headPair : B ⊗[k] R →ₗ[k] B :=
  TensorProduct.lift ((Algebra.lmul k B).toLinearMap.comp
      (IsScalarTower.toAlgHom k R B).toLinearMap).flip

theorem headPair_tmul (a : B) (r : R) : headPair k R B (a ⊗ₜ[k] r) = r • a := by
  rw [headPair,TensorProduct.lift.tmul,Algebra.smul_def]
  rfl

variable (k R B) in
def relRaw : ∀ n, (rel k R B (n+1)).V →ₗ[k] (rel k R B n).V
  | 0 => TensorProduct.mapOfCompatibleSMul R k k B B
  | n+1 => ((headPair k R B).rTensor (tail k R B n).V).comp
      (TensorProduct.assoc k B R (tail k R B n).V).symm.toLinearMap - (tailD k R B n).lTensor B

theorem relRaw_zero (a b : B) : relRaw k R B 0 (a ⊗ₜ[k] b) = a ⊗ₜ[R] b := by
  change TensorProduct.mapOfCompatibleSMul R k k B B (a ⊗ₜ[k] b) = _
  simp

theorem relRaw_succ (n : ℕ) (a : B) (r : R) (x : (tail k R B n).V) :
    relRaw k R B (n+1) (a ⊗ₜ[k] (r ⊗ₜ[k] x)) =
    (r • a) ⊗ₜ[k] x - a ⊗ₜ[k] tailD k R B n (r ⊗ₜ[k] x) := by
  rw [relRaw,LinearMap.sub_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul,headPair_tmul,
    LinearMap.lTensor_tmul]


theorem relRaw_left (n : ℕ) (b : B) (x : (rel k R B (n+1)).V) :
    relRaw k R B n ((rel k R B (n+1)).L b x) =
    (rel k R B n).L b (relRaw k R B n x) := by
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a y =>
    rw [rel_left]
    cases n with
    | zero =>
      rw [relRaw_zero,relRaw_zero]
      exact (LinearMap.rTensor_tmul B (LinearMap.mulLeft R b) y a).symm
    | succ n =>
      change R ⊗[k] (tail k R B n).V at y
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul r z =>
        rw [relRaw_succ,relRaw_succ,map_sub,rel_left,rel_left,Algebra.mul_smul_comm]

theorem relRaw_right (n : ℕ) (b : Bᵐᵒᵖ) (x : (rel k R B (n+1)).V) :
    relRaw k R B n ((rel k R B (n+1)).R b x) =
    (rel k R B n).R b (relRaw k R B n x) := by
  change B ⊗[k] (tail k R B n).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a y =>
    rw [rel_right]
    cases n with
    | zero =>
      rw [relRaw_zero,relRaw_zero]
      exact (LinearMap.lTensor_tmul B (LinearMap.mulRight R b.unop) a y).symm
    | succ n =>
      change R ⊗[k] (tail k R B n).V at y
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
      | tmul r z => rw [tail_right,relRaw_succ,relRaw_succ,map_sub,rel_right,rel_right,
          ← tail_right,tailD_right]

theorem relRaw_zero₂ (n : ℕ) (x : (rel k R B (n+2)).V) :
    relRaw k R B n (relRaw k R B (n+1) x) = 0 := by
  change B ⊗[k] (tail k R B (n+1)).V at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | tmul a y =>
    change R ⊗[k] (tail k R B n).V at y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy,add_zero]
    | tmul r z =>
      rw [relRaw_succ,map_sub]
      cases n with
      | zero =>
        rw [relRaw_zero,relRaw_zero,tailD_zero,TensorProduct.smul_tmul,sub_self]
      | succ n =>
        change R ⊗[k] (tail k R B n).V at z
        rw [tailD_succ,TensorProduct.tmul_sub,map_sub,relRaw_succ]
        induction z using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [map_add,TensorProduct.tmul_add,add_sub_add_comm,hx,hy,add_zero]
        | tmul c u =>
          have h := tailD_zero₂ n (r ⊗ₜ[k] (c ⊗ₜ[k] u))
          rw [tailD_succ,tail_left,map_sub,sub_eq_zero] at h
          rw [tail_left,relRaw_succ,relRaw_succ,h,mul_smul,smul_comm c r]
          abel


variable (k R B) in
def RelWord (n : ℕ) : Type v := (rel k R B n).V

instance (n : ℕ) : AddCommGroup (RelWord k R B n) := (rel k R B n).add
instance (n : ℕ) : Module k (RelWord k R B n) := (rel k R B n).mod
instance (n : ℕ) : Module (B ⊗[k] Bᵐᵒᵖ) (RelWord k R B n) := (rel k R B n).env
instance (n : ℕ) : IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (RelWord k R B n) := (rel k R B n).tower

variable (k R B) in
def relD (n : ℕ) : RelWord k R B (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] RelWord k R B n where
  toFun := relRaw k R B n
  map_add' := map_add (relRaw k R B n)
  map_smul' t x := by
    change relRaw k R B n (t • x) = t • (relRaw k R B n x : RelWord k R B n)
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (relRaw k R B n) (zero_smul (B ⊗[k] Bᵐᵒᵖ) x)).trans
        ((map_zero _).trans (zero_smul (B ⊗[k] Bᵐᵒᵖ) (relRaw k R B n x : RelWord k R B n)).symm)
    | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
    | tmul a b =>
      exact (congrArg (relRaw k R B n) ((rel k R B (n+1)).act a b x)).trans
        ((relRaw_left n a _).trans ((congrArg ((rel k R B n).L a) (relRaw_right n b _)).trans
          ((rel k R B n).act a b _).symm))

variable (k R B) in
theorem rel_onto : Function.Surjective (relD k R B 0) := by
  intro z
  change B ⊗[R] B at z
  change ∃ x, relRaw k R B 0 x = z
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact ⟨a ⊗ₜ[k] b,relRaw_zero a b⟩
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩

end LeanK6.ColoredSpheres.Bar

