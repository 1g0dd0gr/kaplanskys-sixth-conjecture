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

public import LeanK6.ColoredSpheres.RelativeHomology.Sync
public import LeanK6.ColoredSpheres.RibbonOperators.Scale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The four-slot maps land in the required simultaneous eigenspace.
No grading of an arbitrary nongraded representative is assumed. -/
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

def concentrated (z : Chains k B 3) : Prop :=
  ∀ t, synchronized (scale C T t) 2 z = RibbonOperators.weight t α • z

def part : Submodule k (Payload k B 3) where
  carrier := {z | ∀ t, applyAll (scale C T t) 3 z = RibbonOperators.weight t α • z}
  zero_mem' := by intro t; rw [map_zero,smul_zero]
  add_mem' := by
    intro x y hx hy t
    rw [map_add,hx t,hy t,smul_add]
  smul_mem' := by
    intro c x hx t
    rw [map_smul,hx t,smul_comm]

theorem mem_part (z : Payload k B 3) :
    z ∈ part C T α ↔ concentrated C T α (pack k B 2 z) := by
  constructor
  · intro h t
    rw [synchronized_pack,← map_smul]
    exact congrArg (pack k B 2) (h t)
  · intro h t
    have e := h t
    rw [synchronized_pack,← map_smul] at e
    exact (pack k B 2).injective e

theorem part_word (j : Lists α) (x : U j.e) (y : U j.a) (z : U j.b) (w : U j.c) :
    π₀ j.e x ⊗ₜ[k] (π₀ j.a y ⊗ₜ[k] (π₀ j.b z ⊗ₜ[k] π₀ j.c w)) ∈ part C T α := by
  intro t
  have hα : RibbonOperators.weight t α = RibbonOperators.weight t (tally j.e) *
      (RibbonOperators.weight t (tally j.a) * (RibbonOperators.weight t (tally j.b) * RibbonOperators.weight t (tally j.c))) := by
    rw [← weight_append,← weight_append,← weight_append,j.content]
  erw [applyAll_step,applyAll_step,applyAll_step,applyAll_zero,
    scale_single,scale_single,scale_single,scale_single,hα]
  erw [TensorProduct.smul_tmul_smul,TensorProduct.smul_tmul_smul,TensorProduct.smul_tmul_smul]

theorem concentrated_word (j : Lists α) (x : U j.e) (y : U j.a) (z : U j.b) (w : U j.c) :
    concentrated C T α (pack k B 2
      (π₀ j.e x ⊗ₜ[k] (π₀ j.a y ⊗ₜ[k] (π₀ j.b z ⊗ₜ[k] π₀ j.c w)))) :=
  (mem_part C T α _).mp (part_word C T α j x y z w)

end LeanK6.PeriodMaps.Unpack

