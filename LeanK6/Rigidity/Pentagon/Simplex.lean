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

public import LeanK6.Rigidity.Pentagon.Recover
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

namespace Ordered

def point (x : Config m) : Open m r := ⟨represented r x,_,rfl⟩

section Stable

variable [Fact (2 ≤ m)]

def simplex (m : ℕ) [Fact (2 ≤ m)] : Set (Fin m → ℝ) :=
  {x | StrictMono x ∧ x (start m) = 0 ∧ x (finish m) = 1}

theorem convex : Convex ℝ (simplex m) := by
  intro x hx y hy a b ha hb e
  refine ⟨increasing_convex hx.1 hy.1 ha hb e,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,hx.2.1,hy.2.1,smul_zero,zero_add]
  · simpa only [Pi.add_apply,Pi.smul_apply,hx.2.2,hy.2.2,smul_eq_mul,mul_one] using e

def chart (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Open m r ≃ₜ ↥(simplex m) where
  toFun q := ⟨pos q.val,pos_strict q,pos_start q.val,pos_finish q.val⟩
  invFun x := point ⟨x.val,x.property.1⟩
  left_inv q := Subtype.ext (recover q)
  right_inv x := by
    apply Subtype.ext
    funext i
    change pos (represented r ⟨x.val,x.property.1⟩) i = x.val i
    rw [pos_represented]
    simp only [x.property.2.1,x.property.2.2,sub_zero,div_one]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_pos i).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact represented_continuous.comp (continuous_subtypeVal.subtype_mk _)

theorem nonempty (m : ℕ) [Fact (2 ≤ m)] : (simplex m).Nonempty :=
  Set.nonempty_coe_sort.mp ⟨chart m 1 (point (marks m 1 (by simp)))⟩

end Stable

theorem contractible (m r : ℕ) [NeZero r] : ContractibleSpace (Open m r) := by
  by_cases h : 2 ≤ m
  · let : Fact (2 ≤ m) := ⟨h⟩
    exact (chart m r).contractibleSpace_iff.mpr (convex.contractibleSpace (nonempty m))
  let : Subsingleton (Open m r) := ⟨fun x y => by
    apply Subtype.ext
    apply (coords_embedding m r).isEmbedding.injective
    funext p
    obtain ⟨⟨i,j,k⟩,a,b⟩ := p
    exact False.elim (by change i < j at a; change j < k at b; omega)⟩
  let : Nonempty (Open m r) := ⟨point (marks m 1 (by simp))⟩
  infer_instance

@[instance_reducible] def smoothPaths (x y : Open m r) : Unique (Path.Homotopic.Quotient x y) := by
  let : ContractibleSpace (Open m r) := contractible m r
  exact ((simply_connected_iff_unique_homotopic (Open m r)).mp inferInstance).2 x y |>.some

def interiorPath (x y : Open m r) : Path x y := (smoothPaths x y).default.out

theorem homotopic {x y : Open m r} (δ δ' : Path x y) : Path.Homotopic δ δ' := by
  let : ContractibleSpace (Open m r) := contractible m r
  exact SimplyConnectedSpace.paths_homotopic δ δ'

end Ordered

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
