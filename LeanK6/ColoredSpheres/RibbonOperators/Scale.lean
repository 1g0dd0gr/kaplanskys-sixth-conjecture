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

public import LeanK6.ColoredSpheres.RibbonOperators.DiskBraid
public import LeanK6.ColoredSpheres.RelativeHomology.Lists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Independent color scaling on the disk algebra -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

open DirectSum
variable {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)


open LeanK6.PeriodMaps.FourFaces

variable [Fintype I] (t : I → k)
local notation "B" => DiskAlg C T

def weight (v : I → ℕ) : k := ∏ i, t i ^ v i

theorem weight_zero : weight t 0 = 1 := by simp [weight]

theorem weight_add (u v : I → ℕ) : weight t (u + v) = weight t u * weight t v := by
  simp only [weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem weight_append (p q : List I) :
    weight t (tally (p++q)) = weight t (tally p) * weight t (tally q) := by
  rw [← weight_add]
  exact congrArg _ (funext (tally_append p q))

def scaleMap : Module.End k B :=
  diskLift C T (fun p => weight t (tally p) • single C T p) (by
    intro p q f hf x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,single_move C T hf,tally_perm.mpr hf.perm])

theorem scaleMap_single (p : List I) (x : U p) :
    scaleMap C T t (single C T p x) = weight t (tally p) • single C T p x := by
  rw [scaleMap,diskLift_single,LinearMap.smul_apply]

theorem scaleMap_one : scaleMap C T t 1 = 1 := by
  change scaleMap C T t (single C T [] (1:k)) = single C T [] (1:k)
  rw [scaleMap_single,show tally ([]:List I) = 0 by ext; simp [tally],weight_zero,one_smul]

theorem scaleMap_mul (x y : B) :
    scaleMap C T t (x*y) = scaleMap C T t x * scaleMap C T t y := by
  induction x using disk_ind C T with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,hx,hz]
  | of p x =>
    induction y using disk_ind C T with
    | zero => simp
    | add y z hy hz => simp only [mul_add,map_add,hy,hz]
    | of q y =>
      rw [single_mul,scaleMap_single,scaleMap_single,scaleMap_single,weight_append,
        smul_mul_assoc,mul_smul_comm,mul_smul,single_mul]

def scale : B →ₐ[k] B where
  toFun := scaleMap C T t
  map_zero' := map_zero _
  map_one' := scaleMap_one C T t
  map_add' := map_add _
  map_mul' := scaleMap_mul C T t
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,scaleMap_one]

theorem scale_single (p : List I) (x : U p) :
    scale C T t (single C T p x) = weight t (tally p) • single C T p x :=
  scaleMap_single C T t p x

theorem scale_equiv : Equivariant (diskAct C T) (diskAct C T) (scale C T t).toLinearMap := by
  intro g x
  induction x using disk_ind C T with
  | zero => simp
  | add x z hx hz => simp only [map_add,hx,hz]
  | of p x => simp only [AlgHom.toLinearMap_apply,diskAct_single,scale_single,map_smul]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


