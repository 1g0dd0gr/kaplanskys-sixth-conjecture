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

public import LeanK6.ColoredSpheres.RelativeHomology.Windows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Naturality of the two end operators for arbitrary quadruples of maps into the disk
algebra.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
variable {E A C D : Type*} [AddCommGroup E] [Module k E] [AddCommGroup A] [Module k A]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  (e : J →ₐ[k] Module.End k E) (a : J →ₐ[k] Module.End k A)
  (b : J →ₐ[k] Module.End k C) (c : J →ₐ[k] Module.End k D)
  (f : E →ₗ[k] B) (g : A →ₗ[k] B) (h : C →ₗ[k] B) (j : D →ₗ[k] B)
  (hf : Equivariant e τ f) (hg : Equivariant a τ g)
  (hh : Equivariant b τ h) (hj : Equivariant c τ j)

def cast4 : E ⊗[k] (A ⊗[k] (C ⊗[k] D)) →ₗ[k] Payload k B 3 :=
  TensorProduct.map f (TensorProduct.map g (TensorProduct.map h j))

include hf hg hh hj in
theorem cast4_equiv : Equivariant (pair e (pair a (pair b c))) (tensorAct τ 3) (cast4 f g h j) :=
  pair_map _ _ _ _ _ _ hf (pair_map _ _ _ _ _ _ hg (pair_map _ _ _ _ _ _ hh hj))

theorem cast4_pure (x : E) (y : A) (z : C) (w : D) :
    cast4 f g h j (x ⊗ₜ[k] (y ⊗ₜ[k] (z ⊗ₜ[k] w))) =
      f x ⊗ₜ[k] (g y ⊗ₜ[k] (h z ⊗ₜ[k] j w)) := by
  change TensorProduct.map f (TensorProduct.map g (TensorProduct.map h j)) _ = _
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]

def exchange (X : Type*) [AddCommGroup X] [Module k X] :
    Module.End k (E ⊗[k] (A ⊗[k] X)) :=
  let α := TensorProduct.assoc k E A X
  α.toLinearMap.comp (((T.fullTurn e a).toLinearMap.rTensor X).comp α.symm.toLinearMap)

theorem exchange_apply {X : Type*} [AddCommGroup X] [Module k X] (x : E) (y : A) (z : X) :
    exchange T e a X (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      TensorProduct.assoc k E A X (T.fullTurn e a (x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
  simp only [exchange,LinearMap.comp_apply,LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul]

theorem assoc_map {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (l : X →ₗ[k] Y) (z : E ⊗[k] A) (v : X) :
    TensorProduct.map f (TensorProduct.map g l)
      (TensorProduct.assoc k E A X (z ⊗ₜ[k] v)) =
    TensorProduct.assoc k B B Y (TensorProduct.map f g z ⊗ₜ[k] l v) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
  | tmul x y => simp only [TensorProduct.assoc_tmul,TensorProduct.map_tmul]

include hf hg in
theorem exchange_natural {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (l : X →ₗ[k] Y) (z : E ⊗[k] (A ⊗[k] X)) :
    TensorProduct.map f (TensorProduct.map g l) (exchange T e a X z) =
      turnFirst τ T Y (TensorProduct.map f (TensorProduct.map g l) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul y z =>
      rw [exchange_apply,assoc_map f g l,TensorProduct.map_tmul,TensorProduct.map_tmul,turnFirst_apply]
      have hturn (w : E ⊗[k] A) :
          T.fullTurn τ τ (TensorProduct.map f g w) = TensorProduct.map f g (T.fullTurn e a w) := by
        rw [T.fullTurn_apply,T.natural e τ a τ f g hf hg,T.natural a τ e τ g f hg hf]
        rfl
      rw [← hturn,TensorProduct.map_tmul]

def sourceTurn (edge : Bool) : Module.End k (E ⊗[k] (A ⊗[k] (C ⊗[k] D))) :=
  if edge then exchange T e a (C ⊗[k] D) else (exchange T a b D).lTensor E

include hf hg hh in
theorem cast4_turn (edge : Bool) (x : E ⊗[k] (A ⊗[k] (C ⊗[k] D))) :
    cast4 f g h j (sourceTurn T e a b edge x) = actAt τ T edge (cast4 f g h j x) := by
  cases edge with
  | true => exact exchange_natural τ T e a f g hf hg (TensorProduct.map h j) x
  | false =>
    change TensorProduct.map f (TensorProduct.map g (TensorProduct.map h j))
      ((exchange T a b D).lTensor E x) = (turnFirst τ T B).lTensor B
      (TensorProduct.map f (TensorProduct.map g (TensorProduct.map h j)) x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [LinearMap.lTensor_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.lTensor_tmul,
        exchange_natural τ T a b g h hg hh j]

end LeanK6.PeriodMaps.Unpack

