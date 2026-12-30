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

public import LeanK6.Moduli.Relabeling.CurveMarking

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

variable [NeZero r] {p : Stable m r} {g : Gauge m r} {T : Moduli.Tree m}
  {A B : Distance m} (c : Disk m)

theorem fixed_factor (h : rotate g p = p) (k : A.Same B (forget p)) : A.factor g = B.factor g := by
  have e := k.le.rotate_root g
  rw [h] at e
  apply div_eq_one.mp
  refine Subtype.ext (Units.ext ?_)
  exact mul_right_cancel₀ k.nonzero (e.symm.trans (one_mul _).symm)

theorem fixed_axis (h : rotate g p = p) (l : forget p ∈ T.locus)
    {V : T.Node} (a b : Moduli.Tree.Axis V) : a.multiplier g = b.multiplier g := by
  have x : a.low.Same b.low (forget p) := Distance.same_of_forks l a.below b.below
  have y : a.high.Same b.high (forget p) := Distance.same_of_forks l a.above b.above
  rw [Moduli.Tree.Axis.multiplier,Moduli.Tree.Axis.multiplier,fixed_factor h x,fixed_factor h y]

local notation "σ" => positions m c

theorem fixed_cut (h : rotate g p = p) (l : forget p ∈ T.locus) (D : Cut m) :
    (cut σ D).factor (tree σ T) (markingGauge r c g) = D.factor T g := by
  rw [Cut.factor,Cut.factor]
  by_cases v : D.val ∈ T.vertices
  · rw [dite_eq_left v,dite_eq_left ((cut_mem σ T D).mpr v),strand_eq]
    exact fixed_axis h l (Weight.backAxis σ (D.strand v)) (Moduli.Tree.axis (D.strand v))
  rw [dite_eq_right v,dite_eq_right (mt (cut_mem σ T D).mp v)]

variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)

theorem fixed_mark (h : rotate g p = p) (l : forget p ∈ T.locus) (i : Option (Fin m)) :
    Distance.tangentFactor (mark σ i) ((tree σ T).marking hm (mark σ i)) (markingGauge r c g) =
      Distance.tangentFactor i (T.marking hm i) g := by
  have t := fixed_factor h ((Weight.back_at σ l i).same (Distance.marking_at hm l i))
  cases i with
  | none => exact t
  | some j =>
    change (g.val ((positions m c).symm (σ j)) ((positions m c).symm (σ j)) * (Weight.backMark σ T (some j)).factor g)⁻¹ =
      (g.val j j * (T.marking hm (some j)).factor g)⁻¹
    rw [Equiv.symm_apply_apply,t]

theorem fixed_weight (h : rotate g p = p) (l : forget p ∈ T.locus) (k : Index m) :
    weightAt hm (tree σ T) (markingGauge r c g) (idx σ k) = weightAt hm T g k := by
  rcases k with i|D
  · exact fixed_mark c h l i
  exact fixed_cut c h l D

omit [Fact (2 ≤ m)] in
theorem marking_vicinity (l : p ∈ T.vicinity) : c • p ∈ (tree σ T).vicinity := by
  rw [← Moduli.Tree.mem_locus,Moduli.relabel]
  have u := (coarse σ (Coarse.fromCurve _ (Moduli.Tree.mem_locus.mpr l))).curve_mem
  rwa [coarse_curve,Coarse.curve_fromCurve] at u

theorem reindexed_weight (h : rotate g p = p) (k : Index m) :
    weightAt hm (reconstruct (c • p)) (markingGauge r c g) (idx σ k) =
      weightAt hm (reconstruct p) g k := by
  have t : rotate (markingGauge r c g) (c • p) = c • p := by rw [← marking_action,h]
  exact (weight_agree hm (RootCurve.around _) (marking_vicinity c (RootCurve.around p))
    _ t _).trans (fixed_weight c h (Moduli.Tree.mem_locus.mpr (RootCurve.around p)) k)

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

