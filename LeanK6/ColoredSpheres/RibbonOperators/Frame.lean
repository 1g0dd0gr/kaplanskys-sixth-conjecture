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

public import LeanK6.ColoredSpheres.RibbonOperators.Word
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Diagonal End spaces, tensor frame and fusion of two doubled letters -/
noncomputable section
open LeanK6.RegularTrace
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
local notation "S" => antipode k (A:=J)
local notation "D" => J ⊗[k] J
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] (a : J →ₐ[k] Module.End k X)
  (b : J →ₐ[k] Module.End k Y) (c : J →ₐ[k] Module.End k Z) (T : Crossing k J)

def opAct : J →ₐ[k] Module.End k (Module.End k X) :=
  AlgHom.ofLinearMap ((LinearMap.mul k (Module.End k X)).flip.comp (a.toLinearMap.comp S))
    (by
      ext F x
      change F (a (S 1) x) = F x
      rw [antipode_one,map_one,one_apply_eq_self])
    (by
      intro g h
      ext F x
      change F (a (S (g*h)) x) = F (a (S h) (a (S g) x))
      rw [antipode_product,map_mul,mul_apply_eq_comp])

def endAction : (D) →ₐ[k] Module.End k (Module.End k X) :=
  Algebra.TensorProduct.lift ((Algebra.lmul k (Module.End k X)).comp a) (opAct a)
    (fun _ _ => by apply LinearMap.ext; intro F; rfl)

theorem endAction_apply (g h : J) (F : Module.End k X) :
    endAction a (g ⊗ₜ[k] h) F = a g * F * a (S h) := rfl

theorem endAction_eval (g h : J) (F : Module.End k X) (x : X) :
    endAction a (g ⊗ₜ[k] h) F x = a g (F (a (S h) x)) := rfl

variable [Module.Finite k X] [Module.Finite k Y]

def composeRight (f : X ≃ₗ[k] X) : Module.End k X ≃ₗ[k] Module.End k X where
  toFun g := g.comp f.toLinearMap
  map_add' g h := rfl
  map_smul' t g := rfl
  invFun g := g.comp f.symm.toLinearMap
  left_inv g := by ext x; exact congrArg g (f.apply_symm_apply x)
  right_inv g := by ext x; exact congrArg g (f.symm_apply_apply x)

def fuse : Module.End k X ⊗[k] Module.End k Y ≃ₗ[k] Module.End k (X ⊗[k] Y) :=
  (homTensorHomEquiv k X Y X Y).trans (composeRight (T.linearRaw a b))

theorem fuse_apply (F : Module.End k X) (G : Module.End k Y) (z : X ⊗[k] Y) :
    fuse a b T (F ⊗ₜ[k] G) z = TensorProduct.map F G (pairAction a b T.raw z) := by
  rw [fuse,LinearEquiv.trans_apply,homTensorHomEquiv_apply,
    TensorProduct.homTensorHomMap_apply]
  rfl

theorem fuse_tmul (F : Module.End k X) (G : Module.End k Y) (x : X) (y : Y) :
    fuse a b T (F ⊗ₜ[k] G) (x ⊗ₜ[k] y) =
      ∑ i, F (a (T.l i) x) ⊗ₜ[k] G (b (T.r i) y) := by
  simp only [fuse_apply,Crossing.raw,map_sum,LinearMap.sum_apply,pairAction_tmul,
    TensorProduct.map_tmul]

def frame (W : Label k J) : Label k (D) where
  X := Module.End k W.X
  act := endAction W.act

variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
def diagonal (i : Fin n) := frame (letter e i)
abbrev doubleWord (p : List (Fin n)) := wordOf (diagonal e) p

end RibbonOperators

end LeanK6.ColoredSpheres.Braid

