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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedTransport
public import Mathlib.Topology.Compactification.OnePoint.Basic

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
open scoped OnePoint

abbrev TwoSphere := OnePoint ℂ

def exterior (R : ℝ) : Set TwoSphere := (OnePoint.some '' Metric.closedBall (0 : ℂ) R)ᶜ

theorem exterior_open (R : ℝ) : IsOpen (exterior R) := by
  have hc := isCompact_closedBall (0 : ℂ) R
  exact OnePoint.isOpen_compl_image_coe.mpr ⟨hc.isClosed,hc⟩

theorem exterior_infty (R : ℝ) : ∞ ∈ exterior R := OnePoint.infty_notMem_image_coe

theorem exterior_finite (R : ℝ) (z : ℂ) : (z : TwoSphere) ∈ exterior R ↔ R < ‖z‖ := by
  simp [exterior,Metric.mem_closedBall]

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

theorem continuous_inverse [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space T]
    (f : S → T ≃ₜ T) (hf : Continuous fun v : S × T => f v.1 v.2) :
    Continuous fun v : S × T => (f v.1).symm v.2 := by
  let e : S × T ≃ S × T :=
    { toFun v := (v.1,f v.1 v.2)
      invFun v := (v.1,(f v.1).symm v.2)
      left_inv v := Prod.ext rfl ((f v.1).symm_apply_apply _)
      right_inv v := Prod.ext rfl ((f v.1).apply_symm_apply _) }
  let h : S × T ≃ₜ S × T := Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_fst.prodMk hf)
  exact continuous_snd.comp h.continuous_symm

structure PlaneFamily (S : Type*) [TopologicalSpace S] where
  move : S → ℂ → ℂ
  continuous : Continuous fun v : S × ℂ => move v.1 v.2
  bijective : ∀ s, Function.Bijective (move s)
  support : ∃ R : ℝ, 0 < R ∧ ∀ s z, R ≤ ‖z‖ → move s z = z

namespace PlaneFamily

def pull (f : PlaneFamily S) {g : T → S} (hg : Continuous g) : PlaneFamily T where
  move t := f.move (g t)
  continuous := f.continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  bijective t := f.bijective _
  support := by
    obtain ⟨R,hR,h⟩ := f.support
    exact ⟨R,hR,fun _ => h _⟩

def comp (f g : PlaneFamily S) : PlaneFamily S where
  move s := f.move s ∘ g.move s
  continuous := f.continuous.comp (continuous_fst.prodMk g.continuous)
  bijective s := (f.bijective _).comp (g.bijective _)
  support := by
    obtain ⟨R,hR,h⟩ := f.support
    obtain ⟨R',_,h'⟩ := g.support
    refine ⟨max R R',lt_max_of_lt_left hR,?_⟩
    intro s z hz
    rw [Function.comp_apply,h' s z (max_le_iff.mp hz).2,h s z (max_le_iff.mp hz).1]

variable (f : PlaneFamily S)

theorem map_fixed {R : ℝ} (h : ∀ s z, R ≤ ‖z‖ → f.move s z = z)
    (s : S) (z : TwoSphere) (hz : z ∈ exterior R) :
    OnePoint.map (f.move s) z = z := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (h s z ((exterior_finite _ _).mp hz).le)

theorem continuous_map : Continuous fun q : S × TwoSphere => OnePoint.map (f.move q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,z⟩
  cases z using OnePoint.rec with
  | infty =>
    obtain ⟨R,_,h⟩ := f.support
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    exact (continuous_snd.continuousAt.eventually ((exterior_open R).eventually_mem
      (exterior_infty R))).mono fun q hq => f.map_fixed h q.1 q.2 hq
  | coe z =>
    have e := (IsOpenEmbedding.id (X := S)).prodMap (OnePoint.isOpenEmbedding_coe (X := ℂ))
    apply (e.continuousAt_iff (x := (s,z))).mp
    exact (OnePoint.continuous_coe.comp f.continuous).continuousAt

def sphere (s : S) : TwoSphere ≃ₜ TwoSphere :=
  let e : TwoSphere ≃ TwoSphere := Equiv.optionCongr (Equiv.ofBijective _ (f.bijective s))
  Continuous.homeoOfEquivCompactToT2 (f := e)
    (f.continuous_map.comp (continuous_const.prodMk continuous_id))

theorem sphere_finite (s : S) (z : ℂ) :
    f.sphere s (z : TwoSphere) = (f.move s z : TwoSphere) := rfl

theorem sphere_infty (s : S) : f.sphere s ∞ = ∞ := rfl

theorem continuous_sphere : Continuous fun q : S × TwoSphere => f.sphere q.1 q.2 :=
  f.continuous_map

variable [CompactSpace S] [T2Space S]

theorem continuous_sphere_symm : Continuous fun q : S × TwoSphere => (f.sphere q.1).symm q.2 :=
  continuous_inverse _ f.continuous_sphere

def plane (s : S) : ℂ ≃ₜ ℂ where
  toEquiv := Equiv.ofBijective _ (f.bijective s)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
    ((f.sphere s).continuous_symm.comp OnePoint.continuous_coe)

omit [CompactSpace S] [T2Space S] in
theorem plane_move (s : S) (z : ℂ) : f.plane s z = f.move s z := rfl

theorem continuous_plane_symm : Continuous fun q : S × ℂ => (f.plane q.1).symm q.2 :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.mpr
    (f.continuous_sphere_symm.comp
      (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd)))

def inverse : PlaneFamily S where
  move s := (f.plane s).symm
  continuous := f.continuous_plane_symm
  bijective _ := (f.plane _).symm.bijective
  support := by
    obtain ⟨R,hR,h⟩ := f.support
    exact ⟨R,hR,fun s z hz => (f.plane s).symm_apply_eq.mpr (h s z hz).symm⟩

end PlaneFamily

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
