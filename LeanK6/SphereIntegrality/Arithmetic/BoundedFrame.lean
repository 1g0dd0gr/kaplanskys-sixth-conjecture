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

public import LeanK6.SphereIntegrality.Arithmetic.Source
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Relative compactness of a bounded auxiliary representation.  Passing
to a finite coefficient extension is essential: the unit ball in the
algebraic closure of a p-adic field itself need not be compact. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {Γ I : Type*} [Group Γ] [Fintype I] [DecidableEq I]
  {p : ℕ} [Fact p.Prime] (τ : Γ →* Matrix I I (PadicAlgCl p))

theorem finite_coefficients [Monoid.FG Γ] :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
      ∀ g i j, τ g i j ∈ L := by
  obtain ⟨a,hg,hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  letI : Finite a := hf
  let S := Set.range fun z : a × I × I => τ z.1.val z.2.1 z.2.2
  let L := IntermediateField.adjoin ℚ_[p] S
  refine ⟨L, IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ_[p]) x).isIntegral), ?_⟩
  intro g
  have mg : g ∈ Submonoid.closure a := by rw [hg]; trivial
  induction mg using Submonoid.closure_induction with
  | mem g h =>
    exact fun i j => IntermediateField.subset_adjoin ℚ_[p] S ⟨(⟨g,h⟩,i,j),rfl⟩
  | one =>
    intro i j
    rw [map_one, Matrix.one_apply]
    split
    · exact L.one_mem
    · exact L.zero_mem
  | mul g h _ _ hg hh =>
    intro i j
    rw [map_mul,Matrix.mul_apply]
    exact L.sum_mem (fun k _ => L.mul_mem (hg i k) (hh k j))

theorem compact_entries [Monoid.FG Γ] [ProperSpace ℚ_[p]] (r : ℝ)
    (h : ∀ g i j, ‖τ g i j‖ ≤ r) :
    ∃ C : Set (PadicAlgCl p), IsCompact C ∧ ∀ g i j, τ g i j ∈ C := by
  obtain ⟨L,hL,eL⟩ := finite_coefficients τ
  letI : NormedAlgebra ℚ_[p] (PadicAlgCl p) :=
    ⟨fun r x => by rw [Algebra.smul_def,norm_mul,PadicAlgCl.norm_extends]⟩
  let M := L.toSubalgebra.toSubmodule
  letI : FiniteDimensional ℚ_[p] M := hL
  letI := FiniteDimensional.proper ℚ_[p] M
  refine ⟨_, (isCompact_closedBall (0 : M) r).image continuous_subtype_val, ?_⟩
  intro g i j
  refine ⟨⟨τ g i j,eL g i j⟩,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact h g i j

theorem compact_closure [Monoid.FG Γ] [ProperSpace ℚ_[p]] (r : ℝ)
    (h : ∀ g i j, ‖τ g i j‖ ≤ r) :
    IsCompact (closure (Set.range τ.toHomUnits)) := by
  obtain ⟨C,hC,eC⟩ := compact_entries τ r h
  let U := {A : Matrix I I (PadicAlgCl p) | ∀ i j, A i j ∈ C}
  have hU : IsCompact U :=
    isCompact_pi_infinite (X:=fun _ : I => I → PadicAlgCl p)
      (s:=fun _ => {f : I → PadicAlgCl p | ∀ j, f j ∈ C})
      (fun _ => isCompact_pi_infinite (s:=fun _ : I => C) fun _ => hC)
  have hK := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hU.prod (hU.image MulOpposite.continuous_op))
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨g,rfl⟩
  exact ⟨eC g,τ (g⁻¹),eC g⁻¹,rfl⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
