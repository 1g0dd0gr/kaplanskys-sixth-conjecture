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

namespace Primitive

abbrev Coordinates (A : Collar) (T : Ambient) (q : ℂ → ℂ) :=
  ∀ z ∈ middle, (q z : TwoSphere) = T (A.point z)

namespace Coordinates

variable {A : Collar} {T : Ambient} {q : ℂ → ℂ} (eq : Coordinates A T q)

include eq

theorem continuous : ContinuousOn q middle := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_iff.mpr
  exact (T.continuous.comp_continuousOn (A.cont.mono Collar.middle_shell)).congr
    (fun z hz => eq z hz)

theorem injective : InjOn q middle := by
  intro z hz w hw h
  apply A.inj (Collar.middle_shell hz) (Collar.middle_shell hw)
  apply T.injective
  rw [← eq _ hz,← eq _ hw,h]

theorem inverse :
    ∃ (u : ℂ → ℂ) (V : Set ℂ), V ∈ 𝓝 (0 : ℂ) ∧ ContinuousOn u V ∧ u 0 = 3/2 ∧
      ∀ z ∈ V, q (u z) = z + q (3/2) := by
  have hb : (3/2 : ℂ) ∈ middle := point_base ▸ point_mem 0 0
  let : Nonempty ↥shell := ⟨⟨3/2,Collar.middle_shell hb⟩⟩
  let : CompactSpace ↥shell := isCompact_iff_compactSpace.mp Collar.shell_compact
  let J (v : ↥shell) := T (A.point v.val)
  have cj : Continuous J := T.continuous.comp (continuousOn_iff_continuous_domRestrict.mp A.cont)
  have ij : Function.Injective J :=
    fun x y h => Subtype.ext (A.inj x.property y.property (T.injective h))
  let c (z : ℂ) := (↑(z + q (3/2)) : TwoSphere)
  have cc : Continuous c := OnePoint.continuous_coe.comp (continuous_id.add continuous_const)
  let V := c ⁻¹' (T '' (A.point '' middle))
  have hv : V ∈ 𝓝 (0 : ℂ) := by
    apply ((T.isOpenMap _ A.opened).preimage cc).mem_nhds
    refine ⟨_,mem_image_of_mem A.point hb,?_⟩
    unfold c
    rw [zero_add,eq _ hb]
  let u (z : ℂ) := Function.invFun J (c z)
  have inv (z : ℂ) (hz : z ∈ V) : (u z).val ∈ middle ∧ J (u z) = c z := by
    obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := hz
    let v : ↥shell := ⟨x,Collar.middle_shell hx⟩
    have ev : J v = c z := e
    have k : u z = v := by
      unfold u
      rw [← ev,Function.leftInverse_invFun ij v]
    rw [k]
    exact ⟨hx,ev⟩
  have cu : ContinuousOn u V :=
    (cj.isClosedEmbedding ij).isEmbedding.isInducing.continuousOn_iff.mpr
      (cc.continuousOn.congr fun z hz => (inv z hz).2)
  have right (z : ℂ) (hz : z ∈ V) : q (u z).val = z + q (3/2) := by
    apply OnePoint.coe_injective
    rw [eq _ (inv z hz).1]
    exact (inv z hz).2
  have h0 : (0 : ℂ) ∈ V := mem_of_mem_nhds hv
  refine ⟨fun z => (u z).val,V,hv,continuous_subtypeVal.comp_continuousOn cu,?_,right⟩
  exact eq.injective (inv _ h0).1 hb ((right _ h0).trans (zero_add _))

end Coordinates

end Primitive

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
