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

public import LeanK6.Rigidity.AnnularTwists.PrimitiveChart
public import LeanK6.Rigidity.AnnularTwists.PrimitiveMotion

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

namespace Primitive

def unpack (z : ℂ) := Complex.mk (3-2*‖z‖) (z.arg / -Real.pi)

theorem unpack_cont : ContinuousOn unpack Complex.slitPlane :=
  Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((continuousOn_const.sub (continuousOn_const.mul continuous_norm.continuousOn)).prodMk
      (Complex.continuousOn_arg.div_const _))

def patch := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} ∩ Complex.slitPlane

theorem patch_nhds : patch ∈ 𝓝 (3/2 : ℂ) := by
  have op : IsOpen patch := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).inter Complex.isOpen_slitPlane
  apply op.mem_nhds
  rw [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by norm_num]
  refine ⟨?_,Complex.ofReal_mem_slitPlane.mpr (by norm_num)⟩
  rw [mem_ofPred_eq,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
  norm_num

theorem unpack_point {z : ℂ} (hz : z ∈ patch) :
    point (-(clip (unpack z).re)) (unpack z).im = z := by
  obtain ⟨l,u⟩ := hz.1
  have a : (3-2*‖z‖) ∈ Icc (-1) 1 := by constructor <;> linarith
  have b : -(3-2*‖z‖) ∈ Icc (-1) 1 := by constructor <;> linarith
  have c : z.arg / -Real.pi ∈ Icc (-1) 1 := by
    apply abs_le.mp
    rw [abs_div,abs_neg,abs_of_pos Real.pi_pos]
    exact (div_le_one Real.pi_pos).mpr z.abs_arg_le_pi
  change point (-(clip (3-2*‖z‖))) (z.arg / -Real.pi) = z
  rw [point,radius,turn,clip_of a,clip_of b,clip_of c,
    show (3 + -(3-2*‖z‖)) / 2 = ‖z‖ by ring,mul_comm (-Real.pi),
    div_mul_cancel₀ _ (neg_ne_zero.mpr Real.pi_pos.ne'),Circle.coe_exp,mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

theorem Coordinates.unit {A : Collar} {T : Ambient} {q : ℂ → ℂ}
    (eq : Coordinates A T q) :
    Index.weight (family eq.continuous eq.injective 0) = 1 ∨
    Index.weight (family eq.continuous eq.injective 0) = -1 := by
  rw [invariant]
  obtain ⟨u,V,hv,cu,h0,right⟩ := eq.inverse
  have h : V ∩ u ⁻¹' patch ∈ 𝓝 (0 : ℂ) :=
    inter_mem hv ((cu.continuousAt hv) (by rw [h0]; exact patch_nhds))
  apply Index.local_unit _ h (unpack ∘ u)
    (unpack_cont.comp (cu.mono inter_subset_left) (fun _ hz => hz.2.2))
  intro z hz hn
  have e : movement q 1 ((unpack ∘ u) z) = z := by
    rw [movement_one,Function.comp_apply,unpack_point hz.2,right z hz.1,add_sub_cancel_right]
  refine ⟨?_,e⟩
  intro k
  rw [k,movement_one,Complex.zero_re,Complex.zero_im,clip_zero,neg_zero,point_base,sub_self] at e
  exact hn e.symm

end Primitive

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
