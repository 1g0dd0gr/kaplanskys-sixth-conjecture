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

public import LeanK6.ColoredSpheres.InvariantHomology.RelWords

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar

universe u v

variable (k : Type u) (R B : Type v) [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B]

/-- Isolate the last tensor factor. -/
theorem rightStrip (n : ℕ) :
    ∃ (Y : Type (max u v)) (_ : AddCommGroup Y) (_ : Module k Y)
      (φ : (tail k R B n).V ≃ₗ[k] Bᵐᵒᵖ ⊗[k] Y),
        ∀ (b : Bᵐᵒᵖ) (x : (tail k R B n).V), φ ((tail k R B n).Rg b x) =
          ((Algebra.lmul k Bᵐᵒᵖ b).rTensor Y) (φ x) := by
  induction n with
  | zero =>
    let Y := ULift.{v} k
    let φ : B ≃ₗ[k] Bᵐᵒᵖ ⊗[k] Y :=
      (MulOpposite.opLinearEquiv k).trans ((TensorProduct.rid k Bᵐᵒᵖ).symm.trans
        ((ULift.moduleEquiv (R := k) (M := k)).symm.lTensor Bᵐᵒᵖ))
    refine ⟨Y,inferInstance,inferInstance,φ,?_⟩
    intro b x
    simp only [φ, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply]
    rfl
  | succ n ih =>
    obtain ⟨Y,ha,hm,φ,hφ⟩ := ih
    let e := TensorProduct.leftComm k R Bᵐᵒᵖ Y
    refine ⟨R ⊗[k] Y,inferInstance,inferInstance,(φ.lTensor R).trans e,?_⟩
    intro b x
    change R ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add a c ha hc => simp only [map_add,ha,hc]
    | tmul a z =>
      rw [tail_right,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
        LinearEquiv.lTensor_tmul,LinearEquiv.lTensor_tmul,hφ]
      generalize φ z = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
      | tmul c y => simp only [e,LinearMap.rTensor_tmul,TensorProduct.leftComm_tmul]


/-- Both end factors supply the regular action of the enveloping ring. -/
theorem free_relword (n : ℕ) : Module.Free (B ⊗[k] Bᵐᵒᵖ) (RelWord k R B (n+1)) := by
  obtain ⟨Y,ha,hm,φ,hφ⟩ := rightStrip k R B n
  let e := (φ.lTensor B).trans (TensorProduct.assoc k B Bᵐᵒᵖ Y).symm
  have he (a : B) (b : Bᵐᵒᵖ) (x : RelWord k R B (n+1)) :
      e ((a ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • e x := by
    have he' : e ((a ⊗ₜ[k] b) • x) =
        e ((rel k R B (n+1)).L a ((rel k R B (n+1)).R b x)) :=
      congrArg e ((rel k R B (n+1)).act a b x)
    rw [he']
    clear he'
    change B ⊗[k] (tail k R B n).V at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,smul_add,hx,hy]
    | tmul c z =>
      rw [rel_right,rel_left]
      simp only [e,LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul,hφ]
      generalize φ z = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,smul_add,hx,hy]
      | tmul d y =>
        rw [LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul,
          TensorProduct.assoc_symm_tmul,TensorProduct.smul_tmul',smul_eq_mul,
          Algebra.TensorProduct.tmul_mul_tmul]
        rfl
  let f : RelWord k R B (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] ((B ⊗[k] Bᵐᵒᵖ) ⊗[k] Y) := {
    toFun := e
    map_add' := map_add e
    map_smul' := by
      intro t x
      change e (t • x) = t • e x
      induction t using TensorProduct.inductionOn with
      | tmul a b => exact he a b x
      | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb] }
  have : Module.Free (B ⊗[k] Bᵐᵒᵖ) ((B ⊗[k] Bᵐᵒᵖ) ⊗[k] Y) :=
    Module.Free.of_basis ((Module.Free.chooseBasis k Y).baseChange (B ⊗[k] Bᵐᵒᵖ))
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f e.bijective).symm

instance proj_relword (n : ℕ) : Projective (B ⊗[k] Bᵐᵒᵖ) (RelWord k R B (n+1)) := by
  have := free_relword k R B n
  infer_instance

end Divisibility.InvariantHomology.Outside
