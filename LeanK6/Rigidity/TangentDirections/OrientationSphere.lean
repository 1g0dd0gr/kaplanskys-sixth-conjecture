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

public import LeanK6.Rigidity.TangentDirections.OrientationChange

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped OnePoint Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

open Tangent Differential

variable {f : Ambient} {p : TwoSphere}

theorem locally_signed (hf : Diffeo f) (p : TwoSphere) :
    ∀ᶠ q in 𝓝 p, PositiveAt f q ↔ PositiveAt f p := by
  obtain ⟨u,c,k⟩ := hf.forward p
  have d := (c.differentiableAt (by simp)).hasFDerivAt
  have j : Jet f p u (fderiv ℝ u 0) := ⟨d,k⟩
  have t : ContinuousAt (fun z => jacobian (fderiv ℝ u z)) 0 :=
    jacobian_continuous.continuousAt.comp (c.continuousAt_fderiv (by simp))
  have g : ∀ᶠ z in 𝓝 (0:ℂ), 0 < jacobian (fderiv ℝ u z) ↔ PositiveAt f p := by
    rcases lt_or_gt_of_ne (j.nonzero hf) with h|h
    · filter_upwards [t.eventually (gt_mem_nhds h)] with x hx
      rw [j.positive_iff]
      exact iff_of_false (not_lt_of_ge (le_of_lt hx)) (not_lt_of_ge h.le)
    filter_upwards [t.eventually (lt_mem_nhds h)] with x hx
    exact iff_of_true hx (j.positive_iff.mpr h)
  have z : ∀ᶠ w : ℂ in 𝓝 0, PositiveAt f (coordinate p w) ↔ PositiveAt f p := by
    have a : ContDiffAt ℝ 1 u 0 := c.of_le (by simp)
    filter_upwards [g,k.eventually_nhds,a.eventually (by simp)] with x hx he h
    exact (positive_chart hf.forward he (h.differentiableAt one_ne_zero).hasFDerivAt).trans hx
  have r := ((coordinate p).isOpenMap.comp OnePoint.isOpenMap_coe).image_mem_nhds z
  rw [Function.comp_apply,coordinate_zero] at r
  filter_upwards [r]
  rintro _ ⟨w,hw,rfl⟩
  exact hw

theorem positive_of_at (hf : Diffeo f) (h : PositiveAt f p) : Positive f := by
  let V := {z | PositiveAt f z}
  have op : IsOpen V := isOpen_iff_mem_nhds.mpr fun z hz =>
    (locally_signed hf z).mono fun _ e => e.mpr hz
  have oc : IsOpen Vᶜ := isOpen_iff_mem_nhds.mpr fun z hz =>
    (locally_signed hf z).mono fun _ e => mt e.mp hz
  have all : V = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp oc,op⟩ ⟨p,h⟩
  intro q
  exact show q ∈ V by rw [all];exact mem_univ _

theorem carries_iff {x y : ℂ} (hf : Diffeo f) :
    Carries x y f ↔ Positive f ∧ Pushes x y Complex.I Complex.I f := by
  have model {u : ℂ → ℂ} {L : Matrix} (k : Coordinates x y f u) (d : HasFDerivAt u L 0) :
      Jet f x u L := ⟨d,by rw [k.mark]; exact k.near⟩
  constructor
  · rintro ⟨u,k,L,d,e,h⟩
    apply And.intro _ (show Pushes x y Complex.I Complex.I f from ⟨u,k,L,d,e⟩)
    apply positive_of_at hf ((model k d).positive_iff.mpr _)
    simpa only [jacobian,e,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero] using h
  rintro ⟨h,u,k,L,d,e⟩
  refine ⟨u,k,L,d,e,?_⟩
  simpa only [jacobian,e,Complex.I_re,Complex.I_im,mul_one,mul_zero,sub_zero]
    using (model k d).positive_iff.mp (h x)

variable {α : Type*} (p : List α)

def Framing (π : young p.get) (f : Ambient) : Prop :=
  ∀ i, Positive f ∧ Pushes (location p i) (location p (π.val i)) Complex.I Complex.I f

theorem framing_iff {π : young p.get} (hf : Diffeo f) :
    Framing p π f ↔ Marked p π f :=
  forall_congr' fun _ => (carries_iff hf).symm

theorem framing_iff_positive (hn : 0 < p.length) {π : young p.get} :
    Framing p π f ↔ Positive f ∧
      ∀ i, Pushes (location p i) (location p (π.val i)) Complex.I Complex.I f :=
  ⟨fun g => ⟨(g ⟨0,hn⟩).1,fun i => (g i).2⟩,fun g i => ⟨g.1,g.2 i⟩⟩

variable {p} {π τ : young p.get} {g : Ambient}

theorem Framing.mul (h : Framing p π f) (k : Framing p τ g)
    (hf : Diffeo f) (hg : Diffeo g) : Framing p (π*τ) (f*g) :=
  (framing_iff p (hf.comp hg)).mpr (((framing_iff p hf).mp h).mul ((framing_iff p hg).mp k))

theorem Framing.inv (h : Framing p π f) (hf : Diffeo f) : Framing p π⁻¹ f⁻¹ :=
  (framing_iff p hf.inv).mpr (((framing_iff p hf).mp h).inv hf)

end Smooth
end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
