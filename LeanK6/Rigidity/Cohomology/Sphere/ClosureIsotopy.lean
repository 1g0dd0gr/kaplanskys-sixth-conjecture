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

public import LeanK6.Rigidity.Cohomology.Sphere.CenteredMotion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter

structure CompactDiffeo (G : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 G
  bijective : Function.Bijective G
  support : ∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖z‖ → G z = z
  regular : ∀ z, Function.Injective (fderiv ℝ G z)

namespace CompactDiffeo

variable {G : ℂ → ℂ}

def shrink (G : ℂ → ℂ) (t : I) (z : ℂ) : ℂ :=
  z + (t : ℝ) • (G ((t : ℝ)⁻¹ • z) - (t : ℝ)⁻¹ • z)

theorem shrink_start (G : ℂ → ℂ) : shrink G 0 = id := by
  funext z
  simp [shrink]

theorem shrink_scale (G : ℂ → ℂ) {t : I} (ht : t ≠ 0) :
    shrink G t = (t : ℝ) • (G ∘ ((t : ℝ)⁻¹ • (id : ℂ → ℂ))) := by
  funext z
  rw [shrink,smul_sub,smul_inv_smul₀ (unitInterval.coe_ne_zero.mpr ht),add_sub_cancel]
  rfl

theorem shrink_finish (G : ℂ → ℂ) : shrink G 1 = G := by
  funext z
  simp [shrink]

theorem shrink_fixed {R : ℝ} (h : ∀ z, R ≤ ‖z‖ → G z = z) (t : I) {z : ℂ}
    (hz : (t : ℝ) * R ≤ ‖z‖) : shrink G t z = z := by
  by_cases ht : t = 0
  · rw [ht,shrink_start,id_eq]
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr ht))
  have he : R ≤ ‖(t : ℝ)⁻¹ • z‖ := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp]
    exact (le_inv_mul_iff₀ hp).mpr hz
  rw [shrink,h _ he,sub_self,smul_zero,add_zero]

theorem shrink_bijective (h : CompactDiffeo G) (t : I) :
    Function.Bijective (shrink G t) := by
  by_cases ht : t = 0
  · rw [ht,shrink_start]
    exact Function.bijective_id
  have ha {r : ℝ} (hr : r ≠ 0) : Function.Bijective (r • (id : ℂ → ℂ)) := by
    exact ⟨(show Function.LeftInverse (r⁻¹ • (id : ℂ → ℂ)) (r • (id : ℂ → ℂ))
      from fun z => inv_smul_smul₀ hr z).injective,
      fun w => ⟨r⁻¹ • w,smul_inv_smul₀ hr w⟩⟩
  rw [shrink_scale _ ht]
  have hc := unitInterval.coe_ne_zero.mpr ht
  exact (ha hc).comp (h.bijective.comp (ha (inv_ne_zero hc)))

theorem displacement_bound (h : CompactDiffeo G) :
    ∃ C : ℝ, ∀ z, ‖G z - z‖ ≤ C := by
  obtain ⟨R,hR,hr⟩ := h.support
  refine ⟨2*R,fun z => ?_⟩
  by_cases hz : R ≤ ‖z‖
  · rw [hr _ hz,sub_self,norm_zero]
    positivity
  have hG : ‖G z‖ < R := by
    by_contra! hg
    exact hz ((h.bijective.1 (hr _ hg)) ▸ hg)
  exact (norm_sub_le _ _).trans (by linarith)

theorem shrink_continuous (h : CompactDiffeo G) :
    Continuous fun q : I × ℂ => shrink G q.1 q.2 := by
  let b (q : I × ℂ) := (q.1 : ℝ)
  have hb : Continuous b := continuous_subtypeVal.comp continuous_fst
  apply continuous_snd.add
  rw [continuous_iff_continuousAt]
  rintro ⟨t,z⟩
  by_cases ht : t = 0
  · subst t
    obtain ⟨C,hC⟩ := h.displacement_bound
    have hc : Continuous (fun q => b q * C) := hb.mul continuous_const
    have hu : Tendsto (fun q => b q * C) (𝓝 (0,z)) (𝓝 0) := by
      simpa [b] using (hc.continuousAt (x := (0,z))).tendsto
    unfold ContinuousAt
    simp only [show ((0 : I) : ℝ) = 0 from rfl,zero_smul]
    apply squeeze_zero_norm _ hu
    intro q
    change ‖b q • (G ((b q)⁻¹ • q.2) - (b q)⁻¹ • q.2)‖ ≤ b q * C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg q.1.2.1]
    exact mul_le_mul_of_nonneg_left (hC _) q.1.2.1
  have hn : b (t,z) ≠ 0 := unitInterval.coe_ne_zero.mpr ht
  have hg : ContinuousAt (fun q => (b q)⁻¹ • q.2) (t,z) :=
    (hb.continuousAt.inv₀ hn).smul continuousAt_snd
  exact hb.continuousAt.smul ((h.smooth.continuous.continuousAt.comp hg).sub hg)

def alexander (h : CompactDiffeo G) : PlaneFamily I where
  move := shrink G
  continuous := h.shrink_continuous
  bijective := h.shrink_bijective
  support := by
    obtain ⟨R,hR,hr⟩ := h.support
    exact ⟨R,hR,fun t z hz => shrink_fixed hr t
      ((mul_le_of_le_one_left hR.le t.2.2).trans hz)⟩

end CompactDiffeo


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
