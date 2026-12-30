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

public import LeanK6.Rigidity.AnnularTwists.Phase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open CompactDiffeo

variable {U : Set TwoSphere} {a b Q : ℝ} {G : ℂ → ℂ} {m : ℕ}
    {S : Finset (Fin m)} {r : Fin m → ℝ}

namespace Scale

variable (hr : Scale S a b Q r)

def aim (S : Finset (Fin m)) (a : ℝ) (r : Fin m → ℝ) (i : Fin m) :=
  if i ∈ S then a / 2 else r i

include hr in
theorem aim_pos (ha : 0 < a) (i : Fin m) : 0 < aim S a r i := by
  unfold aim
  split_ifs
  · exact half_pos ha
  · exact hr.pos i

include hr in
theorem blend_fixed (f : Fixed U G) (h : Zone U a b) (s : I) (i : Fin m) :
    G (blend s (r i) (aim S a r i) : ℂ) = (blend s (r i) (aim S a r i) : ℂ) := by
  by_cases hi : i ∈ S
  · apply f.small h
    rw [Complex.norm_real,Real.norm_of_nonneg (blend_pos s (hr.pos i) (hr.aim_pos h.positive i)).le]
    rw [aim,ite_eq_left hi]
    exact blend_lt s (hr.inside i hi) (half_lt_self h.positive)
  rw [aim,ite_eq_right hi,blend_same]
  apply f.large h
  rw [Complex.norm_real,Real.norm_of_nonneg (hr.pos i).le]
  exact (hr.outside i hi).le

include hr in
theorem fixed (f : Fixed U G) (h : Zone U a b) (i : Fin m) :
    G (r i : ℂ) = (r i : ℂ) := by
  simpa only [blend_left] using! hr.blend_fixed f h 0 i

variable (D : Distortion G Q) (ha : 0 < a)

def strand (s t : I) (i : Fin m) : ℂ :=
  (amplitude G s t (r i) : ℂ) *
    (D.phase (blend_pos s (hr.pos i) (hr.aim_pos ha i)) t : ℂ)

theorem norm_strand (s t : I) (i : Fin m) :
    ‖hr.strand D ha s t i‖ = amplitude G s t (r i) := by
  rw [strand,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (D.amplitude_pos (hr.pos i) s t).le]

theorem strand_inj (s t : I) : Function.Injective (hr.strand D ha s t) := by
  intro i j e
  apply D.amplitude_inj hr s t
  exact ((hr.norm_strand D ha s t i).symm.trans (congrArg (fun z : ℂ => ‖z‖) e)).trans (hr.norm_strand D ha s t j)

def track (s t : I) : Conf m :=
  ⟨hr.strand D ha s t,hr.strand_inj D ha s t⟩

theorem track_cont (hG : CompactDiffeo G) :
    Continuous (fun p : I × I => hr.track D ha p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
  have cr : Continuous (fun p : I × I => radial G p.2 (r i)) :=
    hG.shrink_continuous.comp (continuous_snd.prodMk continuous_const)
  have cs : Continuous (fun p : I × I => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have ca : Continuous (fun p : I × I => amplitude G p.1 p.2 (r i)) :=
    ((continuous_const.sub cs).mul cr.norm).add (cs.mul continuous_const)
  have cu : Continuous (fun p : I × I => blend p.1 (r i) (aim S a r i)) :=
    ((continuous_const.sub cs).mul continuous_const).add (cs.mul continuous_const)
  exact (Complex.continuous_ofReal.comp ca).mul
    (D.continuous_phase hG (fun p => blend_pos p.1 (hr.pos i) (hr.aim_pos ha i))
      cu continuous_snd).subtypeVal

end Scale

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
