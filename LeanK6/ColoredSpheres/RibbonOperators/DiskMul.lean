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

public import LeanK6.ColoredSpheres.RibbonOperators.Quot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Concatenation descends to the disk word quotient -/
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
local notation "α" => fun p => Label.act (wordOf C p)

local notation "B" => DiskAlg C T

def concatenate (p q : List I) : U p →ₗ[k] U q →ₗ[k] B :=
  TensorProduct.curry ((single C T (p++q)).comp (joinOf C p q).toLinearMap)

theorem concatenate_apply (p q : List I) (x : U p) (y : U q) :
    concatenate C T p q x y = single C T (p++q) (joinOf C p q (x ⊗ₜ[k] y)) := rfl

theorem concatenate_move {p q r s : List I} {f : U p ≃ₗ[k] U r} {g : U q ≃ₗ[k] U s}
    (hf : Walk C T f) (hg : Walk C T g) (x : U p) (y : U q) :
    concatenate C T r s (f x) (g y) = concatenate C T p q x y := by
  have h := single_move C T (hf.join hg) (joinOf C p q (x ⊗ₜ[k] y))
  rw [mapJoin_tmul] at h
  exact h

theorem concatenate_descends (p : List I) (x : U p) :
    descends C T (fun q => concatenate C T p q x) :=
  fun {_ _} _ hf y => concatenate_move C T (.refl p) hf x y

def concatLeft (p : List I) : U p →ₗ[k] Module.End k B where
  toFun x := diskLift C T _ (concatenate_descends C T p x)
  map_add' x y := by
    apply disk_ext C T
    intro q z
    simp only [LinearMap.add_apply,diskLift_single,map_add]
  map_smul' r x := by
    apply disk_ext C T
    intro q z
    simp only [LinearMap.smul_apply,diskLift_single,map_smul,RingHom.id_apply]

theorem concatLeft_single (p q : List I) (x : U p) (y : U q) :
    concatLeft C T p x (single C T q y) = concatenate C T p q x y :=
  diskLift_single C T _ (concatenate_descends C T p x) q y

theorem concatLeft_descends : descends C T (concatLeft C T) := by
  intro p q f hf x
  apply disk_ext C T
  intro r y
  rw [concatLeft_single,concatLeft_single]
  exact concatenate_move C T hf (.refl r) x y

def diskProduct : B →ₗ[k] Module.End k B := diskLift C T _ (concatLeft_descends C T)

theorem diskProduct_apply (p q : List I) (x : U p) (y : U q) :
    diskProduct C T (single C T p x) (single C T q y) =
      single C T (p++q) (joinOf C p q (x ⊗ₜ[k] y)) := by
  rw [diskProduct,diskLift_single,concatLeft_single,concatenate_apply]

def diskUnit : B := single C T [] (1 : k)

theorem diskProduct_unit (x : B) : diskProduct C T (diskUnit C T) x = x := by
  induction x using disk_ind C T with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | of p x => rw [diskUnit,diskProduct_apply,join_nil,one_smul]; rfl

theorem diskProduct_right (x : B) : diskProduct C T x (diskUnit C T) = x := by
  induction x using disk_ind C T with
  | zero => simp
  | add x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy]
  | of p x =>
    rw [diskUnit,diskProduct_apply,← single_change C T (List.append_nil p),join_right,one_smul]

theorem diskProduct_assoc (x y z : B) :
    diskProduct C T (diskProduct C T x y) z = diskProduct C T x (diskProduct C T y z) := by
  induction x using disk_ind C T with
  | zero => simp
  | add x w hx hw => simp only [map_add,LinearMap.add_apply,hx,hw]
  | of p x =>
    induction y using disk_ind C T with
    | zero => simp
    | add y w hy hw => simp only [map_add,LinearMap.add_apply,hy,hw]
    | of q y =>
      induction z using disk_ind C T with
      | zero => simp
      | add z w hz hw => simp only [map_add,LinearMap.add_apply,hz,hw]
      | of r z =>
        rw [diskProduct_apply,diskProduct_apply,diskProduct_apply,diskProduct_apply,
          ← single_change C T (List.append_assoc p q r),join_assoc]

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

