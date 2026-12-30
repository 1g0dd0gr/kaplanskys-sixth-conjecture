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

public import LeanK6.Rigidity.AnnularTwists.TubeTurn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval ContDiff

namespace Tube

namespace ShellEmbedding

variable {f : ℂ → ℂ} (h : ShellEmbedding f)

def sphere : Ambient := h.turn.onePointCongr

theorem sphere_apply (z : ℂ) : h.sphere z = (extend f 1 z : TwoSphere) := rfl

theorem sphere_support {q : TwoSphere}
    (hq : q ∉ (fun z : ℂ => (f z : TwoSphere)) '' band) : h.sphere q = q := by
  cases q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have a : z ∉ f '' band := by
      rintro ⟨w,hw,rfl⟩
      exact hq ⟨w,hw,rfl⟩
    rw [h.sphere_apply,h.outside 1 (fun _ u => Spin.finish u) a]

theorem sphere_diffeo : Smooth.Diffeo h.sphere := by
  have k := (Collar.band_compact.image_of_continuousOn
    (OnePoint.continuous_coe.comp_continuousOn (h.continuous.mono Collar.band_shell))).isClosed
  have e : (OnePoint.infty : TwoSphere) ∈ ((fun z : ℂ => (f z : TwoSphere)) '' band)ᶜ := by
    rintro ⟨z,_,hz⟩
    exact OnePoint.coe_ne_infty _ hz
  have a : ∀ᶠ q in 𝓝 OnePoint.infty, h.sphere q = q := by
    filter_upwards [k.isOpen_compl.mem_nhds e] with q hq
    exact h.sphere_support hq
  refine ⟨Smooth.sphere_of_plane (h.smooth_extend 1 (fun _ u => Spin.finish u)) h.sphere_apply a,
    Smooth.sphere_of_plane (h.smooth_extend (-1) (fun _ u => reverse u)) (fun _ => rfl) ?_⟩
  filter_upwards [a] with q hq
  exact h.sphere.symm_apply_eq.mpr hq.symm

def collar (B : Ambient) : Collar where
  point z := B.symm (f z)
  inj := fun _ hx _ hy e => h.injective hx hy (OnePoint.coe_injective (B.symm.injective e))
  cont := (B.symm.continuous.comp OnePoint.continuous_coe).comp_continuousOn h.continuous
  opened := by
    simpa only [image_image] using B.symm.isOpenMap _ (OnePoint.isOpenMap_coe _ h.opened)

def twist (B : Ambient) : Ambient := B⁻¹ * (h.sphere * B)

theorem twist_diffeo {B : Ambient} (hb : Smooth.Diffeo B) : Smooth.Diffeo (h.twist B) :=
  hb.inv.comp (h.sphere_diffeo.comp hb)

theorem supported (B : Ambient) : (h.collar B).Supported (h.twist B) := by
  intro q hq
  apply B.symm_apply_eq.mpr
  apply h.sphere_support
  rintro ⟨z,hz,e⟩
  exact hq ⟨z,hz,B.symm_apply_eq.mpr e⟩

theorem dehn (B : Ambient) : (h.collar B).Dehn (h.twist B) := by
  obtain ⟨χ,c,a,b,w⟩ := Spin.profile
  refine ⟨h.supported B,χ,c,a,b,?_⟩
  intro z hz
  change B.symm (h.sphere (B (B.symm (f z)))) = B.symm (f _)
  rw [Homeomorph.apply_symm_apply,h.sphere_apply,h.on_image 1 (Collar.band_middle hz),w]

end ShellEmbedding

end Tube

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
