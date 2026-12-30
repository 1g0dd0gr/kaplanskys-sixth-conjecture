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

public import LeanK6.Moduli.Stacks.Properness.Point
public import LeanK6.Moduli.Stacks.EtaleCharts.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open Filter Topology LeanK6.Divisibility.Algebraic.UltrapowerBounds

variable {U R : Affine} {s t : Regular R U}

theorem Affine.closed_coordinates (X : Affine) : IsClosed (X.locus ℂ) := by
  have e : X.locus ℂ =
      ⋂ j : X.J, {x : X.I → ℂ | PolynomialData.value (X.eqn j) x = 0} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun j => isClosed_eq
    ((PolynomialData.smooth (d := 1) (X.eqn j)).continuous) continuous_const

theorem Affine.compact_bound (X : Affine) (r : ℝ) :
    IsCompact {x : X.C | ‖x.val‖ ≤ r} := by
  have e : {x : X.C | ‖x.val‖ ≤ r} =
      Subtype.val ⁻¹' Metric.closedBall (0 : X.I → ℂ) r := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
  rw [e]
  exact X.closed_coordinates.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall _ _)

theorem Valuative.compact (h : Valuative s t) :
    ∃ K : Set U.C, IsCompact K ∧ ∀ x : U.C, ∃ r : R.C, s.map r = x ∧ t.map r ∈ K := by
  classical
  by_contra hbad
  have bad (b : ℝ) : ∃ x : U.C, ∀ r : R.C, s.map r = x → b < ‖(t.map r).val‖ := by
    by_contra! H
    exact hbad ⟨_,U.compact_bound b,H⟩
  choose x hx using bad
  let u := Ultrafilter.of (atTop : Filter ℝ)
  obtain ⟨r,hs,ht⟩ := h (Power u ℂ) (integers u) (constants u) (point u x)
  obtain ⟨g,rfl⟩ := points_onto u r
  rw [map_point] at hs ht
  obtain ⟨B,hB⟩ := bound u ht
  have hb : ∀ᶠ i in (u : Filter ℝ), B ≤ i :=
    (eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,e,hi,le⟩ := (((point_eq u).mp hs).and (hB.and hb)).exists
  exact (hx i (g i) e).not_ge (hi.trans le)

theorem ValuativeDiagonal.proper (h : ValuativeDiagonal s t) :
    IsProperMap (fun r : R.C => (s.map r,t.map r)) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨s.continuous.prodMk t.continuous,?_⟩
  intro u y hy
  have ht (p : Regular R U) {a : U.C} (hp : Tendsto p.map (u : Filter R.C) (𝓝 a)) :
      ∀ j, (p.app (point (X := R) u id)).val j ∈ integers u := by
    rw [map_point]
    intro j
    exact mem_of_tendsto u (((continuous_subtypeVal.tendsto a).comp hp).apply_nhds j)
  obtain ⟨B,hB⟩ := bound u (h (Power u ℂ) (integers u) (constants u) (point u id)
    (ht s hy.fst_nhds) (ht t hy.snd_nhds))
  obtain ⟨x,_,hx⟩ := (R.compact_bound B).ultrafilter_le_nhds u (le_principal_iff.mpr hB)
  exact ⟨x,hx⟩

end LeanK6.Divisibility.Algebraic
end
