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

public import LeanK6.Rigidity.SphereActions.Order
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

/-! §4.1. An explicit finite cover of the moduli of stable spheres with m
marks in a disk and one outer mark, ramified to the order r along the
boundary. An open sphere is a configuration of distinct points z i of the
plane modulo affine maps, and the cover adjoins the r-th roots w i j of the
differences of the marks. For three marks it is the Fermat curve of degree
r. A stable sphere is recorded by the ratios of the roots with one mark in
common, which are points of the Riemann sphere. The compact space is the
closure of the space of open spheres. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology

/-- Roots of the differences of m distinct points of the plane. -/
structure Roots (m r : ℕ) where
  w : Fin m → Fin m → ℂ
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0
  ne : ∀ i j, i ≠ j → w i j ≠ 0
  add : ∀ i k j, i ≤ k → k ≤ j → w i k ^ r + w k j ^ r = w i j ^ r

/-- The ratios of the roots. -/
abbrev Ratios (m : ℕ) := Fin m → Fin m → Fin m → OnePoint ℂ

variable {m r : ℕ}

def Roots.ratio (u : Roots m r) : Ratios m := fun i j k => ((u.w i j / u.w i k : ℂ) : OnePoint ℂ)

variable (m r) in
/-- The stable spheres, as limits of open spheres. -/
def stable : Set (Ratios m) := closure (Set.range (Roots.ratio (m := m) (r := r)))

variable (m r) in
abbrev Stable := ↥(stable m r)

instance : CompactSpace (Stable m r) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def Roots.toStable (u : Roots m r) : Stable m r := ⟨u.ratio,subset_closure ⟨u,rfl⟩⟩

theorem dense_open : DenseRange (Roots.toStable (m := m) (r := r)) := by
  intro x
  have h : x.val ∈ closure (Subtype.val '' Set.range (Roots.toStable (m := m) (r := r))) := by
    rw [← Set.range_comp]
    exact x.property
  exact (closure_subtype.mpr h)

namespace Roots
variable (u : Roots m r)

/-- The marks, with the first one at the origin. -/
def mark [NeZero m] (i : Fin m) : ℂ := u.w 0 i ^ r

theorem mark_sub [NeZero m] {i j : Fin m} (h : i ≤ j) : u.mark j - u.mark i = u.w i j ^ r :=
  sub_eq_of_eq_add' (u.add 0 i j (Fin.zero_le i) h).symm

theorem dist_mark [NeZero m] (i j : Fin m) : dist (u.mark i) (u.mark j) = ‖u.w i j‖ ^ r := by
  rcases le_total i j with h | h
  · rw [dist_comm,dist_eq_norm,u.mark_sub h,norm_pow]
  · rw [dist_eq_norm,u.mark_sub h,norm_pow,u.symm j i]

end Roots

theorem le_of_pow_le {x : ℝ} (hx : 0 ≤ x) {r m : ℕ} (hr : r ≠ 0) (hm : 1 ≤ m) (h : x ^ r ≤ m) :
    x ≤ m := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hm) hc.le
  have h2 : x ≤ x ^ r := le_self_pow₀ h1 hr
  linarith

variable (m) in
/-- The bounded ratios. -/
def bounded : Set (OnePoint ℂ) := (↑) '' Metric.closedBall (0 : ℂ) m

theorem bounded_closed : IsClosed (bounded m) :=
  ((isCompact_closedBall (0 : ℂ) m).image OnePoint.continuous_coe).isClosed

variable (m) in
/-- The clusters of marks are intervals. -/
def planar : Set (Ratios m) :=
  {y | ∀ i k j, i ≤ k → k ≤ j → y i k j ∈ bounded m ∧ y j k i ∈ bounded m}

theorem planar_closed : IsClosed (planar m) := by
  have e : planar m = ⋂ i, ⋂ k, ⋂ j, ⋂ (_ : i ≤ k), ⋂ (_ : k ≤ j),
      ({y : Ratios m | y i k j ∈ bounded m} ∩ {y | y j k i ∈ bounded m}) := by
    ext y
    simp only [planar,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_inter_iff]
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  · exact bounded_closed.preimage (by fun_prop)
  · exact bounded_closed.preimage (by fun_prop)

end LeanK6.PeriodMaps.Spheres
end
