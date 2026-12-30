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

public import LeanK6.Rigidity.Cohomology.Sphere.Unnormalize
public import LeanK6.Rigidity.Cohomology.Sphere.SphericalFixed
public import LeanK6.Rigidity.Cohomology.Sphere.IsotopyIndependence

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


open Topology Filter Punctured
open scoped OnePoint

namespace AffineAt

variable {m : ℕ} {x y : Ordered (m+1)} {f : Ambient}

def plane (h : AffineAt x y f) : ℂ → ℂ :=
  finitePart (conjugate x y f) (conjugate_infty h)

theorem plane_eq (h : AffineAt x y f) (z : ℂ) :
    (h.plane z : TwoSphere) = conjugate x y f z := finitePart_eq _ _ _

theorem plane_inverse (h : AffineAt x y f) : Function.LeftInverse h.inverse.plane h.plane := by
  intro z
  apply OnePoint.coe_injective
  rw [plane_eq,plane_eq,conjugate_apply,conjugate_apply,Homeomorph.symm_apply_apply]
  change chart x (f.symm (f ((chart x).symm z))) = _
  rw [Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]

theorem plane_mark (h : AffineAt x y f) (i : Fin m) :
    h.plane (point x i) = point y i :=
  OnePoint.coe_injective ((h.plane_eq _).trans (conjugate_mark h i))

theorem plane_support (h : AffineAt x y f) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖z‖ → h.plane z = z := by
  obtain ⟨r,hr,k⟩ := (Track.of_const (S := I) h).uniform 0
  exact ⟨_,div_pos (norm_pos_iff.mpr (tangent_ne x 0)) hr,fun z hz =>
    OnePoint.coe_injective ((h.plane_eq _).trans (conjugate_far hr (k 0) z hz))⟩

theorem plane_germ (h : AffineAt x y f) (i : Fin m) :
    ∀ᶠ d in 𝓝 (0 : ℂ), h.plane (point x i + d) = point y i +
      Centered.fractional (needle y i / needle x i) (bend x y i) d :=
  ((continuous_const (y := (0 : I))).prodMk continuous_id).continuousAt.tendsto.eventually
    (normalized_near continuous_const (Track.of_const h) i 0)

theorem compactDiffeo (h : AffineAt x y f) (hf : ContDiff ℝ 1 h.plane)
    (hg : ContDiff ℝ 1 h.inverse.plane) : CompactDiffeo h.plane := by
  refine ⟨hf,finitePart_bijective _ _,h.plane_support,?_⟩
  intro z
  have he : h.inverse.plane ∘ h.plane = id := funext h.plane_inverse
  have hd := ((hg.differentiable one_ne_zero _).hasFDerivAt.comp z
    (hf.differentiable one_ne_zero z).hasFDerivAt).fderiv
  rw [he,fderiv_id] at hd
  apply Function.LeftInverse.injective (g := fderiv ℝ h.inverse.plane (h.plane z))
  intro w
  exact congrArg (fun A : Differential.Matrix => A w) hd.symm

theorem planeMotion (h : AffineAt x y f) {G : CompactDiffeo h.plane} :
    PlaneMotion x y G.alexander where
  start := CompactDiffeo.shrink_start _
  target i := by
    change CompactDiffeo.shrink h.plane 1 (point x i) = _
    rw [CompactDiffeo.shrink_finish,h.plane_mark]
  smooth i := G.centered (point_ne _ _)
  terminal i := by
    filter_upwards [h.plane_germ i] with d hd
    change CompactDiffeo.shrink h.plane 1 (point x i+d) -
      CompactDiffeo.shrink h.plane 1 (point x i) = _
    rw [CompactDiffeo.shrink_finish,h.plane_mark,hd,add_sub_cancel_left]

theorem push_of_smooth (h : AffineAt x y f) (hf : ContDiff ℝ 1 h.plane)
    (hg : ContDiff ℝ 1 h.inverse.plane) :
    ∃ a : Path x y, Pushed f a := by
  let G := h.compactDiffeo hf hg
  obtain ⟨a,H,h₀,h₁,ht⟩ := (h.planeMotion (G := G)).adjust
  have he : H.sphere 1 = conjugate x y f := by
    apply Homeomorph.ext
    intro z
    cases z using OnePoint.rec with
    | infty => exact (conjugate_infty h).symm
    | coe z =>
      change (H.move 1 z : TwoSphere) = _
      rw [h₁]
      change (CompactDiffeo.shrink h.plane 1 z : TwoSphere) = _
      rw [CompactDiffeo.shrink_finish,h.plane_eq]
  refine ⟨a,unnormalize x a H,?_,?_,ht.transfer a.continuous⟩
  · rw [unnormalize,a.source,sphere_static H (s := 0) (fun z => congrFun h₀ z),
      mul_one,inv_mul_cancel]
  rw [unnormalize,a.target,he,conjugate,← mul_assoc,inv_mul_cancel_left,
    mul_assoc,inv_mul_cancel,mul_one]

end AffineAt


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
