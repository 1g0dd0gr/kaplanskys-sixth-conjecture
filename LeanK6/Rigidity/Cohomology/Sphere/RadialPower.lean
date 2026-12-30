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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCWinding
public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid
public import LeanK6.Rigidity.Cohomology.Sphere.Circles
public import LeanK6.Rigidity.Cohomology.Sphere.GaugePeripheral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The positive exponential circle in the punctured disk and its based Kummer image. -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

open LeanK6.PeriodMaps.Atlas
open scoped unitInterval

private theorem loop_cast {X : Type*} [TopologicalSpace X] {x y : X} {p q : Path x x}
    (e : y = x) (h : p.Homotopic q) :
    PathClasses.loop (p.cast e e) = PathClasses.loop (q.cast e e) := by
  subst y
  exact loop_eq.mpr h

/-- The slit generator starts at i. The normalized angle divides out precisely that i. -/
theorem positiveCircle_angular :
    PathClasses.loop Rotate.positiveCircle = PathClasses.loop angular := by
  have h := loop_cast (angleOf_base needleRadius needlePositive Punctures.one.upper).symm
    (SphericalChart.expAtI_positive.map needleAngle)
  refine Eq.trans (congrArg PathClasses.loop ?_) h
  apply Path.ext
  funext t
  apply Circle.coe_injective
  change (Rotate.positiveCircle t : ℂ) =
    ((‖Complex.I * (Rotate.positiveCircle t : ℂ)‖ : ℂ)⁻¹ *
      (Complex.I * (Rotate.positiveCircle t : ℂ))) / ((‖Complex.I‖ : ℂ)⁻¹ * Complex.I)
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, Complex.ofReal_one,
    inv_one, one_mul, one_mul, mul_div_cancel_left₀ _ Complex.I_ne_zero]

/-- Move the circular embedding with its base point. Its track at 1 is the given path. -/
private theorem around_circle {a b : Hole} (p : Path a b) :
    PointCollisions.around p (circle b) = PathClasses.loop (circle a) := by
  let H : ContinuousMap.Homotopy (circularEmbed a) (circularEmbed b) := {
    toFun w := circularEmbed (p w.1) w.2
    continuous_toFun := by
      have hv : Continuous (fun w : I × Circle => (circularEmbed (p w.1) w.2).val) := by
        simp only [circularEmbed_val]
        exact (p.continuous.comp continuous_fst).subtype_val.mul continuous_snd.subtype_val
      exact hv.subtype_mk _
    map_zero_left u := by
      change circularEmbed (p 0) u = _
      rw [p.source]
    map_one_left u := by
      change circularEmbed (p 1) u = _
      rw [p.target]
  }
  have hp : (movingStem H 1).cast (circularEmbed_one a).symm (circularEmbed_one b).symm = p :=
    Path.ext (funext fun t => circularEmbed_one (p t))
  rw [PointCollisions.around, ← hp]
  exact loop_cast (circularEmbed_one a).symm (moving_conjugate H angular)

private def radialBase {r : ℝ} (hr : 0 < r) (hR : r < 1) : Hole :=
  ⟨r, (holeRadius _).mpr (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨hr, hR⟩)⟩

private def radialStem (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r) (hR : r < 1) :
    Path half (power n true (radialBase hr hR)) := by
  let p := Path.segment (1 / 2 : ℝ) (r ^ n)
  have hp (t : I) : p t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hc : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo _ _
    apply hc.segment_subset (x := 1 / 2) (y := r ^ n)
      (by norm_num) ⟨pow_pos hr n, pow_lt_one₀ hr.le hR (NeZero.ne n)⟩
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩
  exact {
    toFun t := radialBase (hp t).1 (hp t).2
    continuous_toFun := (Complex.continuous_ofReal.comp p.continuous).subtype_mk _
    source' := Subtype.ext (show (p 0 : ℂ) = 1 / 2 by rw [p.source]; norm_num)
    target' := Subtype.ext (show (p 1 : ℂ) = (r : ℂ) ^ n by rw [p.target, Complex.ofReal_pow])
  }

/-- A positive exponential turn of radius r maps under the nth power to the nth
power of the fixed meridian, based back at 1/2 along the positive real axis. -/
theorem radial_power (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r) (hR : r < 1) :
    ∃ (b : Hole) (q : Path b b), b.val = (r : ℂ) ∧
      (∀ t, (q t).val = (r : ℂ) * (Geo.Rotate.positiveCircle t : ℂ)) ∧
      ∃ s : Path half (power n true b),
        PointCollisions.around s (q.map (power_continuous n true)) =
          (Atlas.PathClasses.loop (circle half)) ^ n := by
  let b := radialBase hr hR
  let q := (Rotate.positiveCircle.map (circularEmbed b).continuous).cast
    (circularEmbed_one b).symm (circularEmbed_one b).symm
  have hq : PathClasses.loop q = PathClasses.loop (circle b) := by
    have h := congrArg (pushAt (circularEmbed b) (circularEmbed_one b)) positiveCircle_angular
    rw [pushAt_loop, pushAt_loop] at h
    exact h
  refine ⟨b, q, rfl, fun t => circularEmbed_val b (Rotate.positiveCircle t), radialStem n hr hR, ?_⟩
  rw [← Cluster.ExpansionData.conjugate_loop, ← push_loop, hq, ← diskWind_step, diskWind_power,
    map_pow, diskWind_step, map_pow, Cluster.ExpansionData.conjugate_loop, around_circle]

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
