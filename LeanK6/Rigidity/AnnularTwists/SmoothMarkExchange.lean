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

public import LeanK6.Rigidity.AnnularTwists.SmoothMarkRealization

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

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Atlas.Punctures

namespace SmoothRotation

open Tangent
variable {α : Type*} (p : List α)

def frame (i : Fin p.length) (v : Needle) : Ordered p.length :=
  ((Start p).1,fun j => if j = i then v else one.upper)

theorem continuous_frame (i : Fin p.length) : Continuous (frame p i) := by
  refine continuous_const.prodMk (continuous_pi fun j => ?_)
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact continuous_id
  simp only [ite_eq_right h]
  exact continuous_const

theorem frame_standard (i : Fin p.length) (t : I) :
    frame p i (expAtI t) = rotateMark p i t := by
  refine Prod.ext rfl (funext fun j => ?_)
  change (if j = i then expAtI t else one.upper) = rotateFrame p i j t
  rw [rotateFrame]
  split <;> rfl

theorem frame_germ (a : Path one.upper one.upper) (i j : Fin p.length) (t : I) (z : ℂ) :
    germ (Start p) (frame p i (a t)) j (location p j+z) =
      location p j + speed a i j t * z := by
  change location p j +
    ((if j = i then a t else one.upper).val / Complex.I) * (location p j+z - location p j) = _
  rw [add_sub_cancel_left,speed]
  split <;> rfl

def bridge {a : Path one.upper one.upper} (i : Fin p.length)
    (h : expAtI.Homotopy a) : C(I × I,Ordered p.length) :=
  ⟨fun q => frame p i (h (q.2,q.1)),
    (continuous_frame p i).comp (h.continuous.comp continuous_swap)⟩

variable {p} {i : Fin p.length} {a : Path one.upper one.upper}

theorem shifted {h : expAtI.Homotopy a} (T : Transport (bridge p i h)) :
    ∃ A : PlaneFamily I, A.sphere 0 = 1 ∧ A.sphere 1 = 1 ∧
      ∀ t z, A.move t z = T.move (t,1) z := by
  let A : PlaneFamily I := {
    move := fun t => T.move (t,1)
    continuous := T.continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    bijective := fun _ => T.bijective _
    support := by
      obtain ⟨R,hr,_,u⟩ := T.support
      exact ⟨R,hr,fun _ => u _⟩ }
  have k (t : I) (ht : t = 0 ∨ t = 1) : A.sphere t = 1 := by
    have e (s : I) : bridge p i h (t,s) = bridge p i h (t,0) := by
      exact congrArg (frame p i) ((h.prop' s t ht).trans (h.prop' 0 t ht).symm)
    apply Homeomorph.ext
    intro z
    cases z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (T.static t e 1 z)
  exact ⟨A,k 0 (.inl rfl),k 1 (.inr rfl),fun _ _ => rfl⟩

theorem reframe {g : Ambient} (u : Pushed g (rotateMark p i)) (ha : a.Homotopic expAtI) :
    ∃ K : I → Ambient, K 0 = 1 ∧ K 1 = g ∧ (Continuous fun q : I × TwoSphere => K q.1 q.2) ∧
      ∀ j, Models (location p j) (location p j) K (fun t d => speed a i j t * d) := by
  obtain ⟨h⟩ := ha.symm
  obtain ⟨T⟩ := FramedMotion.transport (bridge p i h)
  obtain ⟨A,a₀,a₁,atime⟩ := shifted T
  obtain ⟨ρ,hρ,germT⟩ := T.affine
  obtain ⟨G,b₀,b₁,k⟩ := u
  refine ⟨fun t => A.sphere t * G t,by simp [a₀,b₀],by simp [a₁,b₁],
    A.continuous_sphere.comp (continuous_fst.prodMk k.continuous),fun j t => ?_⟩
  have c : Continuous (fun q : I × ℂ => ‖speed expAtI i j q.1 * q.2‖) :=
    (((speed_continuous _ _ _).comp continuous_fst).mul continuous_snd).norm
  filter_upwards [(center_tends (location p j) t).eventually (k.near j t),
    (c.continuousAt (x := (t,0))).eventually (gt_mem_nhds (by simpa using hρ))]
      with q hq sq
  have he : bridge p i h (q.1,0) = rotateMark p i q.1 :=
    (congrArg (frame p i) (h.apply_zero q.1)).trans (frame_standard _ _ _)
  have hf : bridge p i h (q.1,1) = frame p i (a q.1) :=
    congrArg (frame p i) (h.apply_one q.1)
  let z := location p j + q.2
  let w := germ (Start p) (rotateMark p i q.1) j z
  have hw : ‖w-center (bridge p i h (q.1,0)) j‖ ≤ ρ := by
    rw [he]
    change ‖w - location p j‖ ≤ ρ
    unfold w z
    rw [simple,add_sub_cancel_left,add_sub_cancel_left]
    exact sq.le
  change G q.1 z = (w:TwoSphere) at hq
  change A.sphere q.1 (G q.1 z) = (↑(location p j+speed a i j q.1*q.2):TwoSphere)
  rw [hq,PlaneFamily.sphere_finite,atime,germT (q.1,1) j w hw]
  change (↑(germ (bridge p i h (q.1,0)) (bridge p i h (q.1,1)) j w):TwoSphere) = _
  unfold w z
  rw [he,hf,germ_comp,frame_germ]

end SmoothRotation

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
