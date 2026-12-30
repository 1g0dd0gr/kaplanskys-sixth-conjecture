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

public import LeanK6.Rigidity.TangentDirections.FlowDisk
public import LeanK6.Rigidity.Cohomology.Sphere.SphereTransport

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

namespace PlaneFlow

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

structure Spatial (A : S → ℂ → ℂ) : Prop where
  joint : Continuous fun q : S × ℂ => A q.1 q.2
  deriv : Continuous fun q : S × ℂ => fderiv ℝ (A q.1) q.2
  diff : ∀ s, Differentiable ℝ (A s)

namespace Spatial

variable {A B : S → ℂ → ℂ}

theorem pull (h : Spatial A) {f : T → S} (hf : Continuous f) :
    Spatial (fun s => A (f s)) :=
  ⟨h.joint.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    h.deriv.comp ((hf.comp continuous_fst).prodMk continuous_snd), fun _ => h.diff _⟩

theorem comp (h : Spatial A) (k : Spatial B) :
    Spatial (fun s => A s ∘ B s) := by
  refine ⟨h.joint.comp (continuous_fst.prodMk k.joint),?_,fun s => (h.diff _).comp (k.diff _)⟩
  exact ((h.deriv.comp (continuous_fst.prodMk k.joint)).clm_comp k.deriv).congr fun q =>
    (fderiv_comp q.2 (h.diff q.1 _) (k.diff q.1 _)).symm

theorem identity : Spatial (fun _ : S => id) :=
  ⟨continuous_snd,by simp only [fderiv_id]; exact continuous_const,fun _ => differentiable_id⟩

theorem joint_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E × ℂ → ℂ} (h : ContDiff ℝ ∞ Q) :
    Spatial (fun s z => Q (s,z)) := by
  refine ⟨h.continuous,?_,fun _ => (h.comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp)⟩
  have d : Continuous (fun q => (fderiv ℝ Q q).comp (ContinuousLinearMap.inr ℝ E ℂ)) :=
    (h.continuous_fderiv (by simp)).clm_comp continuous_const
  exact d.congr (fun q => ((h.differentiable (by simp) q).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right q.1 q.2)).fderiv.symm)

end Spatial

namespace SmoothPlane
variable {F : ℝ → ℂ → ℂ} (h : SmoothPlane F)

def family (h : SmoothPlane F) : PlaneFamily I where
  move t := F t
  continuous := h.smooth.continuous.comp (continuous_fst.subtypeVal.prodMk continuous_snd)
  bijective _ := h.bijective _
  support := by
    obtain ⟨R,hr,e⟩ := h.support
    exact ⟨R,hr,fun t => e _⟩

theorem spatial : Spatial h.family.move :=
  (Spatial.joint_smooth h.smooth).pull continuous_subtypeVal

end SmoothPlane

namespace Spatial

open Local

abbrev Input (m : ℕ) := (Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)

variable {m : ℕ}

def parts (r : ℝ) (x y : Ordered m) : Input m :=
  (center x,translate r x y,scale r x y)

def formula (r : ℝ) (q : Input m × ℂ) : ℂ :=
  q.2 + ∑ i, correction r (q.1.2.1 i) (q.1.2.2 i) (q.2-q.1.1 i)

theorem formula_smooth (r : ℝ) : ContDiff ℝ ∞ (formula (m := m) r) := by
  apply contDiff_snd.add
  apply ContDiff.sum
  intro i _
  have ev : ContDiff ℝ ∞ (fun v : Fin m → ℂ => v i) :=
    (ContinuousLinearMap.proj i : (Fin m → ℂ) →L[ℝ] ℂ).contDiff
  have z : ContDiff ℝ ∞ (fun q : Input m × ℂ => q.2 - q.1.1 i) :=
    contDiff_snd.sub (ev.comp contDiff_fst.fst)
  exact ((ev.comp contDiff_fst.snd.fst).mul ((amplitude_smooth r).comp z)).add
    ((ev.comp contDiff_fst.snd.snd).mul ((grip_smooth r).comp z))

theorem advance_step {x y : S → Ordered m} (r : ℝ) (hx : Continuous x) (hy : Continuous y) :
    Spatial (fun s => step r (x s) (y s)) := by
  have u : Continuous (fun s => parts r (x s) (y s)) := by
    exact (continuous_pi fun i => (continuous_center i).comp hx).prodMk
      ((continuous_pi fun i => (((continuous_center i).comp hy).sub
        ((continuous_center i).comp hx)).div_const _).prodMk
        (continuous_pi fun i => (continuous_scale r i).comp (hx.prodMk hy)))
  exact (joint_smooth (formula_smooth r)).pull u

theorem stages {S : Type*} [MetricSpace S] (v : C(S × I,Ordered m)) (r : ℝ) (n j : ℕ) :
    Spatial (walk v r n j) := by
  induction j with
  | zero => exact identity
  | succ j ih =>
    exact (advance_step r (continuous_stage v n j) (continuous_stage v n (j+1))).comp ih

end Spatial

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
