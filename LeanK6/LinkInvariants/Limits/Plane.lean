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

public import LeanK6.LinkInvariants.DiagramRefinement.Preservation
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


abbrev Probe := E3 →L[ℝ] ℝ
abbrev Test := E3 → Probe

def area (P Q : Probe) (w : E3) : Probe := (Q w) • P - (P w) • Q

theorem area_self (P Q : Probe) (w : E3) : area P Q w w = 0 := by
  simp [area,mul_comm]

theorem continuous_area (P Q : Probe) : Continuous (area P Q) :=
  (Q.continuous.smul continuous_const).sub (P.continuous.smul continuous_const)

theorem split_line {v w z : E3} (h : ∀ a ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![blend v z a,w]) :
    ∃ P : Probe, P w = 0 ∧ 0 < P v ∧ 0 < P z := by
  let S := Submodule.span ℝ {w}
  have eq : segment ℝ v z = (fun a => blend v z a) '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    rfl
  have k : IsCompact (segment ℝ v z) := by
    rw [eq]
    exact isCompact_Icc.image (by unfold blend; fun_prop)
  have d : Disjoint (S : Set E3) (segment ℝ v z) := by
    rw [eq]
    apply Set.disjoint_left.mpr
    rintro _ g ⟨a,ha,rfl⟩
    obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp g
    exact (linearIndependent_fin2.mp (h a ha)).2 b e
  obtain ⟨P,a,b,f,m,g⟩ := geometric_hahn_banach_closed_compact S.convex S.isClosed_of_finiteDimensional
    (convex_segment v z) k d
  have p : 0 < a := by simpa using f 0 S.zero_mem
  refine ⟨P,?_,p.trans (m.trans (g _ (left_mem_segment ..))),
    p.trans (m.trans (g _ (right_mem_segment ..)))⟩
  by_contra neq
  have j := f ((a / P w) • w) (S.smul_mem _ (Submodule.subset_span (Set.mem_singleton w)))
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ neq] at j
  exact lt_irrefl _ j

theorem choose_test {v w z : E3} (h : ∀ a ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![blend v z a,w]) :
    ∃ L : Test, Continuous L ∧ (∀ w, L w w = 0) ∧ w ≠ 0 ∧ 0 < L w v ∧ 0 < L w z := by
  obtain ⟨P,e,u,d⟩ := split_line h
  have g : w ≠ 0 := (linearIndependent_fin2.mp (h 0 (by simp))).1
  let Q : Probe := innerSL ℝ w
  have q : 0 < Q w := by
    change 0 < inner ℝ w w
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr g)
  refine ⟨area P Q,continuous_area ..,area_self P Q,g,?_,?_⟩
  · simpa [area,e] using mul_pos q u
  simpa [area,e] using mul_pos q d

theorem test_independent {w v : E3} {P : Probe} (h : P w = 0) (g : w ≠ 0) (u : 0 < P v) :
    LinearIndependent ℝ ![v,w] := by
  apply linearIndependent_fin2.mpr
  refine ⟨g,fun a (e : a • w = v) => ?_⟩
  rw [← e,map_smul,h,smul_zero] at u
  exact lt_irrefl _ u

end LeanK6.Divisibility.LinkLimit
end

