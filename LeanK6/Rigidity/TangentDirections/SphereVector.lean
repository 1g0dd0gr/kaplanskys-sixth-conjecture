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

public import LeanK6.Rigidity.TangentDirections.SphereInverse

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
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace Smooth

open Tangent Differential

namespace Pushes

variable {x y z v w d : ℂ} {f g : Ambient}

theorem mark (h : Pushes x y v w f) : f x = (y:TwoSphere) := by
  obtain ⟨_,k,_⟩ := h; exact k.mark

theorem identity (x v : ℂ) : Pushes x x v v 1 :=
  ⟨id,Coordinates.identity x,_,hasFDerivAt_id _,rfl⟩

theorem local_identity (h : ∀ᶠ q : TwoSphere in 𝓝 (x:TwoSphere), f q = q) :
    Pushes x x v v f := by
  refine ⟨id,⟨rfl,?_⟩,_,hasFDerivAt_id _,rfl⟩
  have c : Tendsto (fun z : ℂ => (↑(x+z):TwoSphere)) (𝓝 0) (𝓝 (x:TwoSphere)) := by
    simpa only [add_zero] using (OnePoint.continuous_coe.comp (continuous_const.add
      continuous_id)).continuousAt (x := (0:ℂ)) (f := fun z => (↑(x+z):TwoSphere)) |>.tendsto
  exact c.eventually h

theorem comp (h : Pushes y z w d f) (k : Pushes x y v w g) : Pushes x z v d (f*g) := by
  obtain ⟨u,a,L,hu,hl⟩ := h
  obtain ⟨r,b,M,hr,hm⟩ := k
  exact ⟨u ∘ r,a.compose b hr.continuousAt,_,b.derivative_comp hu hr,
    (congrArg L hm).trans hl⟩

theorem undo {u a : ℂ → ℂ} {L M : Matrix} (hu : Coordinates x y f u)
    (ha : Coordinates y x f⁻¹ a) (d : HasFDerivAt u L 0) (k : HasFDerivAt a M 0) :
    Function.LeftInverse M L := by
  have e := ha.compose hu d.continuousAt
  rw [inv_mul_cancel] at e
  have c := (hu.derivative_comp k d).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (e.same (Coordinates.identity _)))
  exact fun z => congrArg (fun A : Matrix => A z) c

theorem inverse (h : Pushes x y v w f) (hf : Diffeo f) : Pushes y x w v f⁻¹ := by
  obtain ⟨a,k,c⟩ := Coordinates.of_smooth (f := f⁻¹)
    (f.symm_apply_eq.mpr h.mark.symm) hf.backward
  obtain ⟨u,b,L,d,r⟩ := h
  have j := (c.differentiableAt (by simp)).hasFDerivAt
  exact ⟨a,k,_,j,r ▸ undo b k d j v⟩

end Pushes

namespace Joint

variable {F : I → Ambient} {x : ℂ}

theorem jet (h : Joint F) (m : ∀ t, F t x = (x:TwoSphere)) (t : I) :
    Jet (F t) x (model F x x t) (fderiv ℝ (model F x x t) 0) := by
  refine ⟨((h.regular m t).self_of_nhds.slice.differentiableAt one_ne_zero).hasFDerivAt,?_⟩
  rw [m]
  exact (h.canonical m t).near

theorem positive (h : Joint F) (hf : ∀ t, Diffeo (F t)) (e : F 0 = 1)
    (m : ∀ t, F t x = (x:TwoSphere)) (t : I) : Positive (F t) := by
  let L (s : I) := fderiv ℝ (model F x x s) 0
  have cl : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro s
    exact (h.regular m s).self_of_nhds.variation.comp
      (f := fun a => (a,(0:ℂ))) (continuousAt_id.prodMk continuousAt_const)
  have a : jacobian (L 0) = 1 := by
    have u := h.canonical m 0
    rw [e] at u
    have l : L 0 = ContinuousLinearMap.id ℝ ℂ :=
      (h.jet m 0).deriv.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
        (u.same (Coordinates.identity _)))
    rw [l,jacobian_id]
  apply positive_of_at (hf t)
  refine ⟨_,_,h.jet m t,?_⟩
  change 0 < jacobian (L t)
  by_contra! r
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show (0:I) ≤ t from bot_le)
    (jacobian_continuous.comp cl).continuousOn
    (show (0:ℝ) ∈ Icc (jacobian (L t)) (jacobian (L 0)) from ⟨r,a.symm ▸ zero_le_one⟩)
  exact (h.jet m s).nonzero (hf s) hs

theorem carries (h : Joint F) (hf : ∀ t, Diffeo (F t)) (e : F 0 = 1)
    (a : ∀ t, Pushes x x Complex.I Complex.I (F t)) (t : I) :
    Carries x x (F t) :=
  (carries_iff (hf t)).mpr ⟨h.positive hf e (fun s => (a s).mark) t,a t⟩

end Joint

end Smooth

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
