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

public import LeanK6.Rigidity.AnnularTwists.PrimitiveLocal
public import LeanK6.Rigidity.AnnularTwists.PrimitiveEnds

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

open Rotate

namespace Primitive

def adjust (p : I × I) : ℂ :=
  (Circle.exp ((p.1.val - 1)*Real.pi) : ℂ) * (positiveCircle p.2 : ℂ) * (3/2)

theorem adjust_mem (p : I × I) : adjust p ∈ middle := by
  rw [middle,mem_ofPred_eq,adjust,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,
    norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  norm_num

theorem adjust_cont : Continuous adjust :=
  ((Circle.exp.continuous.comp (((continuous_subtypeVal.comp continuous_fst).sub
    continuous_const).mul continuous_const)).subtypeVal.mul
    (positiveCircle.continuous.comp continuous_snd).subtypeVal).mul continuous_const

theorem adjust_left (t : I) : adjust (0,t) = orbit t := by
  have h : (1 - 2 * t.val) ∈ Icc (-1) 1 := by
    constructor <;> linarith [t.property.1,t.property.2]
  rw [adjust,orbit,point,turn,clip_of h,radius,clip_zero,add_zero,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  change (Circle.exp ((0-1)*Real.pi) : ℂ) * (Circle.exp (2*Real.pi*t.val) : ℂ) * (3/2) = _
  rw [← Circle.coe_mul,← Circle.exp_add,
    show (0-1)*Real.pi + 2*Real.pi*t.val = -Real.pi*(1-2*t.val) by ring]

theorem adjust_right (t : I) : adjust (1,t) = (positiveCircle t : ℂ) * (3/2) := by
  rw [adjust,show (1:I).val = 1 from rfl,sub_self,zero_mul,Circle.exp_zero,Circle.coe_one,one_mul]

variable {A : Collar} {T : Ambient} {q : ℂ → ℂ}

theorem Coordinates.nonzero (eq : Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere))
    {z : ℂ} (hz : z ∈ middle) : q z ≠ 0 := by
  intro h
  have e := A.inj (Collar.middle_shell hz) Collar.left_mem
    (T.injective (((eq z hz).symm.trans (congrArg OnePoint.some h)).trans hL.symm))
  have l := hz.2
  rw [e,norm_div,norm_one,Complex.norm_ofNat] at l
  exact lt_irrefl _ l

theorem Coordinates.core (eq : Coordinates A T q) (hL : T A.left = ((0:ℂ):TwoSphere)) :
    Index.ind (fun t => q (orbit t)) =
      Index.ind (fun t => q ((positiveCircle t : ℂ) * (3/2))) := by
  apply Index.hom (F:=fun p => q (adjust p))
  · exact ⟨eq.continuous.comp_continuous adjust_cont adjust_mem,
      fun p => eq.nonzero hL (adjust_mem p)⟩
  · intro s
    simp only [adjust,positiveCircle.source,positiveCircle.target]
  · exact fun t => congrArg q (adjust_left t)
  exact fun t => congrArg q (adjust_right t)

end Primitive

theorem core_primitive (A : Collar) (T : Ambient) (hL : T A.left = ((0:ℂ):TwoSphere))
    (hR : T A.right = ∞) (q : ℂ → ℂ) (eq : ∀ z ∈ middle, (q z : TwoSphere) = T (A.point z)) :
    let j := Index.ind (fun t => q ((Rotate.positiveCircle t : ℂ) * (3/2)))
    j = 1 ∨ j = -1 := by
  have h : Primitive.Coordinates A T q := eq
  have e := h.unit
  rw [Primitive.difference,h.left hL,h.right hR,sub_zero,h.core hL] at e
  exact e

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
