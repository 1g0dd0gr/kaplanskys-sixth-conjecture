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
public import LeanK6.SphereIntegrality.LocalDecompositions.Rescale

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Finset HarmonicMaps

namespace Pieces
variable {K W ι κ : Type} [Field K] [AddCommGroup W] [Module K W]
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : Pieces K W ι) (f : ι → κ)

def combine (k : κ) : W →ₗ[K] W := ∑ i ∈ univ.filter (fun i => f i = k), D.atIndex i

omit [Fintype κ] in
theorem combine_eq (k : κ) (u : W) :
    D.combine f k u = ∑ i ∈ univ.filter (fun i => f i = k), D.atIndex i u := by
  simp only [combine,LinearMap.sum_apply]

omit [Fintype κ] in
theorem combine_hit {i : ι} {k : κ} (e : f i = k) {u : W} (h : u ∈ D.space i) :
    D.combine f k u = u := by
  rw [combine_eq,sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,e⟩)
    (fun j _ ne => D.off ne h)]
  exact D.fixed h

omit [Fintype κ] in
theorem combine_miss {i : ι} {k : κ} (e : f i ≠ k) {u : W} (h : u ∈ D.space i) :
    D.combine f k u = 0 := by
  rw [combine_eq]
  exact sum_eq_zero fun j hj => D.off (fun eq : j = i => e ((congrArg f eq.symm).trans (mem_filter.mp hj).2)) h

def group : Pieces K W κ where
  atIndex := D.combine f
  idem k u := by
    rw [D.combine_eq f k u,map_sum]
    exact Finset.sum_congr rfl fun i hi => D.combine_hit f (mem_filter.mp hi).2 (D.mem i u)
  disj e u := by
    rw [D.combine_eq f _ u,map_sum]
    exact sum_eq_zero fun i hi =>
      D.combine_miss f (Ne.symm <| ne_of_ne_of_eq e (mem_filter.mp hi).2.symm) (D.mem i u)
  total u := by
    simp only [combine_eq,sum_filter]
    rw [sum_comm]
    simpa using D.total u

theorem group_mem {i : ι} {u : W} (h : u ∈ D.space i) : u ∈ (D.group f).space (f i) :=
  ⟨u,D.combine_hit f rfl h⟩

theorem index_group (i : ι) (u : W) :
    D.atIndex i ((D.group f).atIndex (f i) u) = D.atIndex i u := by
  change D.atIndex i (D.combine f (f i) u) = _
  rw [combine_eq,map_sum,sum_eq_single_of_mem i (show i ∈ univ.filter (fun j => f j = f i) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun j _ e => D.disj e.symm u)]
  exact D.idem _ _

theorem space_of_hit (k : κ) {u : W} (p : u ∈ (D.group f).space k) :
    u = ∑ i ∈ univ.filter (fun i => f i = k), D.atIndex i u :=
  ((D.group f).fixed p).symm.trans (D.combine_eq f k u)

end Pieces

namespace Pieces
variable {K W ι κ : Type} [NormedField K] [IsUltrametricDist K]
  [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Pieces K W ι} {n : ℕ} {N M : Bld K W n}

theorem Ortho.group (h : D.Ortho N) (f : ι → κ) : (D.group f).Ortho N := by
  intro k u
  change N.val (D.combine f k u) ≤ _
  rw [combine_eq]
  exact mag_sum N (mag_nonneg _ _) (fun i _ => h i u)

theorem group_peak (h : D.Ortho N) (f : ι → κ) {k : κ} {u : W} (hu : u ≠ 0)
    (e : N.val ((D.group f).atIndex k u) = N.val u) :
    ∃ i, f i = k ∧ N.val (D.atIndex i u) = N.val u := by
  by_contra! bad
  have s := mag_sum_lt N (s := univ.filter (fun i => f i = k)) (f := fun i => D.atIndex i u)
    (mag_pos _ hu) (fun i hi => (h i u).lt_of_ne (bad i (mem_filter.mp hi).2))
  rw [← D.combine_eq] at s
  exact s.ne e

theorem peak_group (h : D.Ortho N) (f : ι → κ) {i : ι} {u : W}
    (e : N.val (D.atIndex i u) = N.val u) :
    N.val ((D.group f).atIndex (f i) u) = N.val u := by
  refine le_antisymm (h.group f _ _) ?_
  exact e.ge.trans ((congrArg N.val (D.index_group f i u)).ge.trans (h i _))

theorem Shifts.group (h : D.Ortho N) (g : D.Ortho M) (f : ι → κ) (r : κ → ℝ)
    (s : D.Shifts N M (r ∘ f)) : (D.group f).Shifts N M r := by
  intro k u hu
  have one (i : ι) (hi : f i = k) :
      M.val (D.atIndex i u) = Real.exp (r k)*N.val (D.atIndex i u) := by
    rw [s i _ (D.mem _ _), Function.comp_apply,hi]
  have cut := D.space_of_hit f k hu
  apply le_antisymm
  · conv_lhs => rw [cut]
    refine mag_sum _ (mul_nonneg (Real.exp_pos _).le (mag_nonneg _ _)) (fun i hi => ?_)
    rw [one i (mem_filter.mp hi).2]
    exact mul_le_mul_of_nonneg_left (h _ _) (Real.exp_pos _).le
  · rw [← le_div_iff₀' (Real.exp_pos _)]
    conv_lhs => rw [cut]
    refine mag_sum _ (div_nonneg (mag_nonneg _ _) (Real.exp_pos _).le) (fun i hi => ?_)
    rw [le_div_iff₀' (Real.exp_pos _),← one i (mem_filter.mp hi).2]
    exact g _ _

end Pieces

end Tilt
end SphereIntegrality
end
