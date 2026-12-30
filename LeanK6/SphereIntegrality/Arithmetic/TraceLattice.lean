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

public import LeanK6.Rigidity.PeriodMaps.Rigidity
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Arithmetic consequences of an individual invariant lattice. -/
noncomputable section
open Module
namespace LeanK6.PeriodMaps.StableLattice
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U : Module.End K V}

theorem matrix_units {ι : Type*} [Fintype ι] [DecidableEq ι] (h : StableLattice U)
    (b : Basis ι K V) {y : K} (hy : (LinearMap.toMatrix b b U).charpoly.IsRoot y) :
    y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ y⁻¹ := by
  obtain ⟨S,fg,sp,st⟩ := h
  obtain ⟨f,hf,he⟩ := left_eigenfunctional _ hy
  have hn : f.comp b.equivFun.toLinearMap ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := b.equivFun.surjective z
    exact LinearMap.congr_fun h x
  refine unit_of_stable_lattice S fg sp U st _ hn y ?_
  intro x
  change f (b.equivFun (U x)) = y * f (b.equivFun x)
  rw [Basis.equivFun_apply, Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b U, he]

theorem trace [FiniteDimensional K V] [IsAlgClosed K] (h : StableLattice U) :
    IsIntegral ℤ (LinearMap.trace K V U) := by
  rw [LinearMap.trace_eq_matrix_trace K (finBasis K V), Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro y hy
  exact (h.matrix_units (finBasis K V) (Polynomial.isRoot_of_mem_roots hy)).2.1

end LeanK6.PeriodMaps.StableLattice
