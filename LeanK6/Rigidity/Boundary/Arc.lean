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

public import LeanK6.Rigidity.Boundary.PowerSumCurve
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter
open PowerSumCurve
open scoped unitInterval
variable {m r : ℕ} [NeZero r]


/-- The inward real choice of a root remains continuous at zero. -/
def root (r : ℕ) (t : ℝ) : ℂ := ((t ^ (1 / r : ℝ) : ℝ) : ℂ)

omit [NeZero r] in
theorem root_continuous : Continuous (root r) :=
  Complex.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))

theorem pow_root {t : ℝ} (ht : 0 ≤ t) : root r t ^ r = (t : ℂ) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [root,← Complex.ofReal_pow,← Real.rpow_natCast,← Real.rpow_mul ht,
    one_div_mul_cancel hr,Real.rpow_one]

theorem root_zero : root r 0 = 0 :=
  eq_zero_of_pow_eq_zero ((pow_root (r := r) le_rfl).trans Complex.ofReal_zero)

omit [NeZero r] in
theorem root_one : root r 1 = 1 := by rw [root,Real.one_rpow,Complex.ofReal_one]

omit [NeZero r] in
theorem root_div {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    root r (t / u) = root r t / root r u := by
  rw [root,root,root,Real.div_rpow ht hu,Complex.ofReal_div]

def coord (r : ℕ) (t : ℝ) : OnePoint ℂ := ↑(root r t)

omit [NeZero r] in
theorem coord_continuous : Continuous (coord r) := OnePoint.continuous_coe.comp root_continuous

theorem coord_inj {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : coord r t = coord r u) : t = u := by
  have e : root r t = root r u := OnePoint.coe_injective h
  exact Complex.ofReal_injective ((pow_root ht).symm.trans
    ((congrArg (· ^ r) e).trans (pow_root hu)))

def arc (r : ℕ) (t : ℝ) : Ratios 3 := ratios (root r t,root r (1-t),1)

omit [NeZero r] in
theorem arc_value (t : ℝ) : arc r t 0 1 2 = coord r t := by
  change quot (root r t) 1 = _
  rw [quot_of_ne one_ne_zero,div_one]
  rfl

theorem arc_continuous : Continuous (fun t : I => arc r t.val) := by
  have c : Continuous (fun t : I => ((root r t,root r (1-t),1) : Triple)) :=
    (root_continuous.comp continuous_subtypeVal).prodMk
      ((root_continuous.comp (continuous_const.sub continuous_subtypeVal)).prodMk continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro t
  have good : good r (root r t,root r (1-t),1) := by
    refine ⟨?_,fun h => one_ne_zero (congrArg (fun v : Triple => v.2.2) h)⟩
    change root r t ^ r + root r (1-t) ^ r = 1 ^ r
    rw [pow_root t.property.1,pow_root (sub_nonneg.mpr t.property.2),
      ← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_pow]
  exact (ratios_continuousAt good).comp (f := fun t : I => ((root r t,root r (1-t),1) : Triple)) c.continuousAt

/-- Normalize three increasing marks so that the first and last are zero
and one. Ratios of positive roots then depend on the middle mark only. -/
theorem arc_real (x : {x : Fin 3 → ℝ // StrictMono x}) :
    (realRoots r x).ratio = arc r ((x.val 1 - x.val 0)/(x.val 2 - x.val 0)) := by
  let d := x.val 2 - x.val 0
  have a : 0 < x.val 1 - x.val 0 := sub_pos.mpr (x.property (by decide))
  have b : 0 < x.val 2 - x.val 1 := sub_pos.mpr (x.property (by decide))
  have c : 0 < x.val 2 - x.val 0 := sub_pos.mpr (x.property (by decide))
  have n : root r d ≠ 0 := by
    rw [root]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos c _).ne'
  have h : 1 - (x.val 1 - x.val 0)/(x.val 2 - x.val 0) =
      (x.val 2 - x.val 1)/(x.val 2 - x.val 0) := by
    field_simp
    ring
  have e : ((root r d)⁻¹ • ((realRoots r x).w 0 1,(realRoots r x).w 1 2,(realRoots r x).w 0 2) : Triple) =
      (root r ((x.val 1-x.val 0)/d), root r ((x.val 2-x.val 1)/d), (1:ℂ)) := by
    simp only [d,realRoots_w,abs_of_pos a,abs_of_pos b,abs_of_pos c,
      root_div a.le c.le,root_div b.le c.le,Prod.smul_mk,smul_eq_mul,inv_mul_eq_div]
    exact Prod.ext rfl (Prod.ext rfl (div_self n))
  rw [← ratios_of,← ratios_scale _ (inv_ne_zero n),e,arc,h]

/-- Restriction to a triple of marks. -/
def restrict (f : Fin 3 → Fin m) (y : Ratios m) : Ratios 3 :=
  fun i j k => y (f i) (f j) (f k)

theorem restrict_real (f : Fin 3 → Fin m) (hf : StrictMono f)
    (x : {x : Fin m → ℝ // StrictMono x}) :
    restrict f (realRoots r x).ratio =
      arc r ((x.val (f 1) - x.val (f 0))/(x.val (f 2) - x.val (f 0))) :=
  arc_real (r := r) ⟨x.val ∘ f,x.property.comp hf⟩

/-- The triple ratio formulas persist on the closure by compactness of
the interval of possible middle positions. -/
theorem restrict_arc (f : Fin 3 → Fin m) (hf : StrictMono f)
    {y : Stable m r} (hy : y ∈ chamber m r) :
    ∃ t : I, restrict f y.val = arc r t := by
  let p : Stable m r → Ratios 3 := fun y => restrict f y.val
  have cp : Continuous p := by
    unfold p restrict
    exact continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      (continuous_apply (f k)).comp ((continuous_apply (f j)).comp
        ((continuous_apply (f i)).comp continuous_subtypeVal))
  have cl := (isCompact_range (arc_continuous (r:=r))).isClosed.preimage cp
  suffices ∀ z ∈ Roots.toStable '' {u : Roots m r | Positive u},
      p z ∈ Set.range (fun t : I => arc r t) by
    obtain ⟨t,ht⟩ := cl.closure_subset_iff.mpr (fun z hz => this z hz) hy
    exact ⟨t,ht.symm⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨x,rfl⟩ := exists_real hu
  have a : x.val (f 0) < x.val (f 1) := x.property (hf (by decide))
  have b : x.val (f 1) < x.val (f 2) := x.property (hf (by decide))
  have c := sub_pos.mpr (a.trans b)
  exact ⟨⟨_,div_nonneg (sub_nonneg.mpr a.le) c.le,
    (div_le_one c).mpr (by linarith)⟩,(restrict_real f hf x).symm⟩

theorem restrict_eq (f : Fin 3 → Fin m) (hf : StrictMono f)
    {y z : Stable m r} (hy : y ∈ chamber m r) (hz : z ∈ chamber m r)
    (e : y.val (f 0) (f 1) (f 2) = z.val (f 0) (f 1) (f 2)) :
    restrict f y.val = restrict f z.val := by
  obtain ⟨s,hs⟩ := restrict_arc f hf hy
  obtain ⟨t,ht⟩ := restrict_arc f hf hz
  change restrict f y.val 0 1 2 = restrict f z.val 0 1 2 at e
  rw [hs,ht,arc_value,arc_value] at e
  rw [hs,ht,coord_inj s.property.1 t.property.1 e]

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
