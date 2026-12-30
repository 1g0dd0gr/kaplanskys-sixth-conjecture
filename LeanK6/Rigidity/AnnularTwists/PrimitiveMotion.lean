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

public import LeanK6.Rigidity.AnnularTwists.PrimitivePolar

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

open Latitude

namespace Primitive

variable {q : ℂ → ℂ}

def movement (q : ℂ → ℂ) (s : I) (z : ℂ) :=
  q (point (-s.val * clip z.re) z.im) - q (point ((1-s.val) * clip z.re) 0)

theorem movement_cont (hc : ContinuousOn q middle)
    {X : Type*} [TopologicalSpace X] {s : X → I} {z : X → ℂ}
    (hs : Continuous s) (hz : Continuous z) :
    Continuous (fun a => movement q (s a) (z a)) := by
  have x := clip_cont.comp (Complex.continuous_re.comp hz)
  have u := continuous_subtypeVal.comp hs
  exact (hc.comp_continuous (continuous_point (u.neg.mul x)
    (Complex.continuous_im.comp hz)) (fun _ => point_mem _ _)).sub
    (hc.comp_continuous (continuous_point ((continuous_const.sub u).mul x)
      continuous_const) (fun _ => point_mem _ _))

theorem movement_zero (q : ℂ → ℂ) (z : ℂ) :
    movement q 0 z = q (point 0 z.im) - q (point z.re 0) := by
  rw [movement,show (0:I).val = 0 from rfl,neg_zero,zero_mul,sub_zero,one_mul,point_zero,point_zero,
    radius,clip_of (clip_mem _)]
  rfl

theorem movement_one (q : ℂ → ℂ) (z : ℂ) :
    movement q 1 z = q (point (-(clip z.re)) z.im) - q (3/2) := by
  rw [movement,show (1:I).val = 1 from rfl,neg_one_mul,sub_self,zero_mul,point_base]

theorem movement_ne (hi : InjOn q middle) (s : I) {z : ℂ} (hz : z ≠ 0) :
    movement q s z ≠ 0 := by
  intro h
  obtain ⟨e,y⟩ := point_inj (hi (point_mem _ _) (point_mem _ _) (sub_eq_zero.mp h))
  have k {a : ℝ} (ha : |a| ≤ 1) : clip (a * clip z.re) = a * clip z.re := by
    apply clip_of
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (clip_mem _))).trans ha
  have hs : |-s.val| ≤ 1 := by rw [abs_neg,abs_of_nonneg s.property.1]; exact s.property.2
  have hs' : |1-s.val| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr s.property.2)]
    exact sub_le_self _ s.property.1
  rw [k hs,k hs'] at e
  exact hz (Complex.ext (clip_eq_zero (by linarith)) y)

def family (hc : ContinuousOn q middle) (hi : InjOn q middle) (s : I) : C(Needle,Needle) where
  toFun z := ⟨movement q s z.val,movement_ne hi s z.property⟩
  continuous_toFun := (movement_cont hc continuous_const continuous_subtypeVal).subtype_mk _

theorem invariant (hc : ContinuousOn q middle) (hi : InjOn q middle) :
    Index.weight (family hc hi 0) = Index.weight (family hc hi 1) := by
  unfold Index.weight
  rw [← Index.ind_path,← Index.ind_path]
  apply Index.hom (F:=fun a => movement q a.1 (Block.ringPath a.2).val)
  · exact ⟨movement_cont hc continuous_fst
      (continuous_subtypeVal.comp (Block.ringPath.continuous.comp continuous_snd)),
      fun _ => movement_ne hi _ (Block.ringPath _).property⟩
  · intro s
    rw [Block.ringPath.source,Block.ringPath.target]
  · exact fun _ => rfl
  exact fun _ => rfl

end Primitive

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
