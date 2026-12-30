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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereTracks
public import Mathlib.Analysis.Calculus.ContDiff.Operations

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


open Topology Filter Rotate.Node
open scoped ContDiff

namespace Smooth

def coordinate (p : TwoSphere) : Ambient :=
  OnePoint.rec (C := fun _ : TwoSphere => Ambient) inversion
    (fun z => (Homeomorph.addLeft z).onePointCongr) p

theorem coordinate_finite (p d : ℂ) :
    coordinate p d = (↑(p+d) : TwoSphere) := rfl

theorem coordinate_zero (p : TwoSphere) : coordinate p (0 : ℂ) = p := by
  cases p using OnePoint.rec with
  | infty => exact reciprocal_zero
  | coe z => rw [coordinate_finite,add_zero]

def At (f : Ambient) (p : TwoSphere) : Prop :=
  ∃ u : ℂ → ℂ, ContDiffAt ℝ ∞ u 0 ∧
    ∀ᶠ d : ℂ in 𝓝 0, f (coordinate p d) = coordinate (f p) (u d)

def Global (f : Ambient) : Prop := ∀ p, At f p

structure Diffeo (f : Ambient) : Prop where
  forward : Global f
  backward : Global f⁻¹

variable {f g : Ambient} {p : TwoSphere}

theorem At.comp (hf : At f (g p)) (hg : At g p) : At (f*g) p := by
  obtain ⟨u,hu,ku⟩ := hf
  obtain ⟨v,hv,kv⟩ := hg
  have hv₀ : v 0 = 0 := by
    have he := kv.self_of_nhds
    rw [coordinate_zero] at he
    exact OnePoint.coe_injective ((coordinate (g p)).injective
      (he.symm.trans (coordinate_zero _).symm))
  have he : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [hv₀] using hv.continuousAt.tendsto
  refine ⟨u ∘ v,(show ContDiffAt ℝ ∞ u (v 0) from hv₀.symm ▸ hu).comp _ hv,?_⟩
  filter_upwards [kv,he.eventually ku] with d hd hk
  rw [Homeomorph.mul_apply,hd,hk]
  rfl

theorem Global.comp (hf : Global f) (hg : Global g) : Global (f*g) :=
  fun p => (hf _).comp (hg p)

theorem Global.refl : Global 1 :=
  fun _ => ⟨id,contDiffAt_id,Eventually.of_forall fun _ => rfl⟩

theorem Diffeo.refl : Diffeo 1 := ⟨Global.refl,by rw [inv_one]; exact Global.refl⟩

theorem Diffeo.comp (hf : Diffeo f) (hg : Diffeo g) : Diffeo (f*g) :=
  ⟨hf.forward.comp hg.forward,by rw [mul_inv_rev]; exact hg.backward.comp hf.backward⟩

theorem Diffeo.inv (hf : Diffeo f) : Diffeo f⁻¹ :=
  ⟨hf.backward,by rw [inv_inv]; exact hf.forward⟩

theorem at_finite {z : ℂ} {u : ℂ → ℂ} (hu : ContDiffAt ℝ ∞ u z)
    (h : ∀ᶠ w : ℂ in 𝓝 z, f w = (u w : TwoSphere)) : At f z := by
  have ht : ContDiffAt ℝ ∞ (fun d : ℂ => z+d) 0 := contDiffAt_const.add contDiffAt_id
  have hv : ContDiffAt ℝ ∞ u (z + 0) := by rwa [add_zero]
  have he : Tendsto (fun d : ℂ => z+d) (𝓝 0) (𝓝 z) := by
    simpa only [add_zero] using ht.continuousAt.tendsto
  refine ⟨fun d => u (z+d) - u z,(hv.comp (f := fun d => z+d) _ ht).sub contDiffAt_const,?_⟩
  filter_upwards [he.eventually h] with d hd
  rw [coordinate_finite,h.self_of_nhds,coordinate_finite,add_sub_cancel]
  exact hd

theorem Global.plane (h : Global f) (hi : f OnePoint.infty = OnePoint.infty) :
    ContDiff ℝ ∞ (finitePart f hi) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨u,hu,k⟩ := h z
  have ht : ContDiffAt ℝ ∞ (fun w : ℂ => w-z) z := contDiffAt_id.sub contDiffAt_const
  have hv : ContDiffAt ℝ ∞ u (z-z) := by rwa [sub_self]
  have he : Tendsto (fun w : ℂ => w-z) (𝓝 z) (𝓝 0) := by
    simpa only [sub_self] using ht.continuousAt.tendsto
  apply (contDiffAt_const (c := finitePart f hi z) |>.add
    (hv.comp (f := fun w => w-z) _ ht)).congr_of_eventuallyEq
  filter_upwards [he.eventually k] with w hw
  change f (coordinate z (w-z)) = coordinate (f z) (u (w-z)) at hw
  apply OnePoint.coe_injective
  rw [coordinate_finite,add_sub_cancel,← finitePart_eq _ hi z,coordinate_finite] at hw
  exact (finitePart_eq _ hi _).trans hw

theorem sphere_of_plane {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (he : ∀ w : ℂ, f w = (u w : TwoSphere))
    (hi : ∀ᶠ z : TwoSphere in 𝓝 OnePoint.infty, f z = z) :
    Global f := by
  intro p
  cases p using OnePoint.rec with
  | coe z => exact at_finite hu.contDiffAt (Eventually.of_forall he)
  | infty =>
    have ht : Tendsto (fun d : ℂ => coordinate OnePoint.infty d) (𝓝 0)
        (𝓝 OnePoint.infty) := by
      simpa only [Function.comp_def,coordinate_zero] using
        (((coordinate OnePoint.infty).continuous.comp OnePoint.continuous_coe).continuousAt
          (x := 0)).tendsto
    refine ⟨id,contDiffAt_id,?_⟩
    filter_upwards [ht.eventually hi] with d hd
    rw [hi.self_of_nhds,id_eq]
    exact hd

end Smooth


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
