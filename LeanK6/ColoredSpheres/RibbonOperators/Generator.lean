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

public import LeanK6.ColoredSpheres.RibbonOperators.Atom
public import LeanK6.ColoredSpheres.RibbonOperators.Tails

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Dilation and finite degree-one generation of the disk -/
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
local notation "χ" => diskAct C T

def atoms : Submodule k B := ⨆ i : I, LinearMap.range (atom C T i)

theorem atom_mem (i : I) (x : (C i).X) : atom C T i x ∈ atoms C T :=
  (le_iSup (fun j => LinearMap.range (atom C T j)) i) (LinearMap.mem_range_self _ _)

theorem single_mem (p : List I) (x : U p) : single C T p x ∈ (atoms C T) ^ p.length := by
  induction p with
  | nil =>
    rw [single_empty,List.length_nil,pow_zero,Submodule.mem_one]
    exact ⟨x,rfl⟩
  | cons i p ih =>
    rw [List.length_cons,pow_succ']
    change (C i).X ⊗[k] (U p) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul x y =>
      rw [← atom_mul]
      exact Submodule.mul_mem_mul (atom_mem C T i x) (ih y)

theorem atoms_total : (⨆ n : ℕ, atoms C T ^ n) = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro x hx
  clear hx
  induction x using disk_ind C T with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of p x => exact (le_iSup (fun n => atoms C T ^ n) p.length) (single_mem C T p x)

theorem atoms_stable : Tails.Stable χ (atoms C T) := by
  intro g x hx
  suffices H : atoms C T ≤ (atoms C T).comap (χ g) from H hx
  refine iSup_le fun i => ?_
  rintro _ ⟨y,rfl⟩
  rw [Submodule.mem_comap,← atom_equiv C T i g y]
  exact atom_mem C T _ _

theorem disk_generated [Fintype I] :
    Tails.Generated χ (scale C T (fun _ => 2)) (atoms C T) := by
  refine ⟨?_,atoms_stable C T,?_,atoms_total C T,scale_equiv C T _,disk_compat C T,
    diskAct_one C T⟩
  · exact Submodule.fg_iSup _ (fun i => Module.Finite.iff_fg.mp inferInstance)
  · let δ := scale C T (fun _ => 2)
    have H : atoms C T ≤ LinearMap.ker (δ.toLinearMap - (2:k) • LinearMap.id) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (atom_scale C T _ i x))
    exact fun y hy => sub_eq_zero.mp (LinearMap.mem_ker.mp (H hy))

end RibbonOperators
end LeanK6.ColoredSpheres.Braid


