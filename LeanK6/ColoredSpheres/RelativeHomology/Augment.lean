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

public import LeanK6.ColoredSpheres.RelativeHomology.Positive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
The disk grading splits off the empty word in degree zero. The complementary summand
is the augmentation subspace.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators FourFaces
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} [DecidableEq I] [Fintype I] (C : I → Label k J)
  (T : LeanK6.ColoredSpheres.Braid.Crossing k J) (α : I → ℕ)
local notation "U" => fun t => Label.X (wordOf C t)
local notation "B" => DiskAlg C T
local notation "π₀" => single C T
open InvariantIntegral

def nonemptyPart : Module.End k B :=
  LinearMap.id - (scale C T (fun _ => 0)).toLinearMap

theorem nonemptyPart_one : nonemptyPart C T 1 = 0 := by
  change 1 - scale C T (fun _ => 0) 1 = 0
  rw [map_one,sub_self]

theorem nonemptyPart_equiv :
    Equivariant (diskAct C T) (diskAct C T) (nonemptyPart C T) := by
  intro g x
  simp only [nonemptyPart,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    scale_equiv C T (fun _ => 0) g x]

theorem nonemptyPart_single {p : List I} (hp : p ≠ []) (x : U p) :
    nonemptyPart C T (π₀ p x) = π₀ p x := by
  change π₀ p x - scale C T (fun _ => 0) (π₀ p x) = π₀ p x
  have hw : RibbonOperators.weight (fun _ : I => (0:k)) (tally p) = 0 := by
    cases p with
    | nil => exact False.elim (hp rfl)
    | cons i t =>
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [tally]
  rw [scale_single,hw,zero_smul,sub_zero]

theorem nonemptyPart_positive {x : B} (hx : x ∈ positives C T) :
    nonemptyPart C T x = x := by
  obtain ⟨p,hp,y,rfl⟩ := hx
  exact nonemptyPart_single C T hp y

theorem nonemptyPart_idem (x : B) :
    nonemptyPart C T (nonemptyPart C T x) = nonemptyPart C T x := by
  induction x using disk_ind C T with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | of p y =>
    by_cases hp : p = []
    · subst p
      change k at y
      rw [single_empty, Algebra.algebraMap_eq_smul_one, map_smul, nonemptyPart_one,
        smul_zero, map_zero]
    · rw [nonemptyPart_single C T hp,nonemptyPart_single C T hp]

theorem positives_mul {x y : B} (hx : x ∈ positives C T) (hy : y ∈ positives C T) :
    x*y ∈ positives C T := by
  obtain ⟨p,hp,v,rfl⟩ := hx
  obtain ⟨q,_,w,rfl⟩ := hy
  exact ⟨p ++ q,by simp [hp],_,single_mul C T p q v w⟩

end LeanK6.PeriodMaps.Unpack

