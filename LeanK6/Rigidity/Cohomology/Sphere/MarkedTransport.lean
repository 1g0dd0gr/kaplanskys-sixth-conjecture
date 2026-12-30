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
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open Topology Filter
open scoped OnePoint

variable {m : ℕ} {x y : Ordered m}

def Follows (f : PlaneFamily I) (a : Path x y) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ t i z, ‖z - center x i‖ ≤ ρ →
    f.move t z = germ x (a t) i z

namespace Follows

variable {f : PlaneFamily I} {a : Path x y} (h : Follows f a)

include h in
theorem maps (t : I) (i : Fin m) : f.move t (center x i) = center (a t) i := by
  obtain ⟨_,hr,h⟩ := h
  rw [h t i _ (by rw [sub_self,norm_zero]; exact hr.le),germ_center]

include h in
theorem derivative (t : I) (i : Fin m) :
    HasDerivAt (f.move t) (tangent (a t) i / tangent x i) (center x i) := by
  obtain ⟨_,hr,h⟩ := h
  apply (germ_deriv x (a t) i _).congr_of_eventuallyEq
  exact (eventually_mem_set.mpr (Metric.closedBall_mem_nhds _ hr)).mono
    fun z hz => h t i z (by rwa [Metric.mem_closedBall,dist_eq_norm] at hz)

include h in
theorem tangent_map (t : I) (i : Fin m) :
    deriv (f.move t) (center x i) * tangent x i = tangent (a t) i := by
  rw [(h.derivative t i).deriv,div_mul_cancel₀ _ (tangent_ne x i)]

end Follows

structure DiskIsotopy (x y : Ordered m) where
  family : PlaneFamily I
  regular : ∀ t, PlaneRegular (family.move t)
  start : ∀ z, family.move 0 z = z
  affine : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t i z, ‖z - center x i‖ ≤ ρ →
    family.move t z = family.move t (center x i) +
      deriv (family.move t) (center x i) * (z - center x i)
  ends : ∀ i, family.move 1 (center x i) = center y i ∧
    deriv (family.move 1) (center x i) * tangent x i = tangent y i

namespace DiskIsotopy

variable (A : DiskIsotopy x y)

theorem slope_ne (t : I) (i : Fin m) : deriv (A.family.move t) (center x i) ≠ 0 := by
  obtain ⟨r,hr,h⟩ := A.affine
  have he := h t i (center x i + r) (by
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])
  intro hz
  rw [hz,zero_mul,add_zero] at he
  exact (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel
    (((A.family.bijective t).1 he).trans (add_zero _).symm))

theorem slope_continuous (i : Fin m) :
    Continuous fun t => deriv (A.family.move t) (center x i) := by
  obtain ⟨r,hr,h⟩ := A.affine
  have c (w : ℂ) : Continuous fun t => A.family.move t w :=
    A.family.continuous.comp (continuous_id.prodMk continuous_const)
  refine ((c (center x i + r)).sub (c (center x i)) |>.div_const (r : ℂ)).congr fun t => ?_
  simp only [Pi.sub_apply]
  rw [h t i (center x i + r) (by
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]),
    add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

def image (t : I) : Ordered m :=
  (⟨A.family.move t ∘ x.1.val,(A.family.bijective t).1.comp x.1.property⟩,
    fun i => ⟨deriv (A.family.move t) (center x i) * tangent x i,
      mul_ne_zero (A.slope_ne _ _) (tangent_ne _ _)⟩)

theorem image_continuous : Continuous A.image := by
  refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).prodMk
    (continuous_pi fun i => ((A.slope_continuous i).mul continuous_const).subtype_mk _)
  exact A.family.continuous.comp (continuous_id.prodMk continuous_const)

theorem image_zero : A.image 0 = x := by
  refine Prod.ext (Subtype.ext (funext fun i => A.start _)) (funext fun i => Subtype.ext ?_)
  change deriv (A.family.move 0) (center x i) * tangent x i = tangent x i
  rw [show A.family.move 0 = id from funext A.start,deriv_id,one_mul]

theorem image_one : A.image 1 = y :=
  Prod.ext (Subtype.ext (funext fun i => (A.ends i).1))
    (funext fun i => Subtype.ext (A.ends i).2)

def trail : Path x y :=
  ⟨⟨A.image,A.image_continuous⟩,A.image_zero,A.image_one⟩

theorem follows : Follows A.family A.trail := by
  obtain ⟨r,hr,h⟩ := A.affine
  refine ⟨r,hr,fun t i z hz => ?_⟩
  rw [h t i z hz,germ]
  change _ = A.family.move t (center x i) +
    (deriv (A.family.move t) (center x i) * tangent x i / tangent x i) * _
  rw [mul_div_cancel_right₀ _ (tangent_ne x i)]

def sphere (t : I) : TwoSphere ≃ₜ TwoSphere := A.family.sphere t

theorem continuous_sphere : Continuous fun v : I × TwoSphere => A.sphere v.1 v.2 :=
  A.family.continuous_sphere

theorem continuous_sphere_symm : Continuous fun v : I × TwoSphere => (A.sphere v.1).symm v.2 :=
  A.family.continuous_sphere_symm

theorem sphere_start (z : TwoSphere) : A.sphere 0 z = z := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (A.start z)

theorem sphere_mark (t : I) (i : Fin m) :
    A.sphere t (center x i) = (center (A.trail t) i : TwoSphere) := rfl

theorem sphere_target (i : Fin m) :
    A.sphere 1 (center x i) = (center y i : TwoSphere) :=
  congrArg OnePoint.some (A.ends i).1

theorem exterior_disk :
    ∃ R : ℝ, 0 < R ∧ IsOpen (exterior R) ∧ ∞ ∈ exterior R ∧
      (∀ t i, (center (A.trail t) i : TwoSphere) ∉ exterior R) ∧
      ∀ t z, z ∈ exterior R → A.sphere t z = z := by
  obtain ⟨R,hR,h⟩ := A.family.support
  obtain ⟨B,_,hb⟩ := Local.radius A.trail.toContinuousMap
  refine ⟨max R B,lt_max_of_lt_left hR,exterior_open _,exterior_infty _,?_,?_⟩
  · intro t i
    rw [exterior_finite,not_lt]
    exact (hb t i).trans (le_max_right _ _)
  intro t z hz
  exact A.family.map_fixed (R := max R B) (fun t z he => h t z (max_le_iff.mp he).1) t z hz

variable {f : PlaneFamily I} {a : Path x y}

def realize (h₀ : ∀ z, f.move 0 z = z) (h : Follows f a)
    (hr : ∀ t, PlaneRegular (f.move t)) : DiskIsotopy x y where
  family := f
  regular := hr
  start := h₀
  affine := by
    obtain ⟨r,hr,k⟩ := (show Follows f a from h)
    refine ⟨r,hr,fun t i z hz => ?_⟩
    rw [k t i z hz,h.maps,(h.derivative _ _).deriv,germ]
  ends i := by
    rw [h.maps,h.tangent_map,a.target]
    exact ⟨rfl,rfl⟩

theorem realize_trail (h₀ : ∀ z, f.move 0 z = z) (h : Follows f a)
    (hr : ∀ t, PlaneRegular (f.move t)) :
    (realize h₀ h hr).trail = a :=
  Path.ext (funext fun t =>
    Prod.ext (Subtype.ext (funext (h.maps t)))
      (funext fun i => Subtype.ext (h.tangent_map t i)))

theorem exists_trail (a : Path x y) :
    ∃ A : DiskIsotopy x y, A.trail = a ∧
      ∀ t z, (∀ u i, 1/2 ≤ ‖z - center (a u) i‖) → A.family.move t z = z := by
  let v : C(Unit × I,Ordered m) := ⟨fun q => a q.2,a.continuous.comp continuous_snd⟩
  obtain ⟨F⟩ := transport v
  let f : PlaneFamily I :=
    { move t := F.move ((),t)
      continuous := F.continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
      bijective _ := F.bijective _
      support := by
        obtain ⟨R,hR,_,h⟩ := F.support
        exact ⟨R,hR,fun _ => h _⟩ }
  have hf : Follows f a := by
    obtain ⟨r,hr,h⟩ := F.affine
    refine ⟨r,hr,fun t i z hz => ?_⟩
    have e : v ((),0) = x := a.source
    exact (h ((),t) i z (by rw [e]; exact hz)).trans
      (congrArg (fun w => germ w (a t) i z) e)
  exact ⟨realize (F.start ()) hf (fun t => F.regular ((),t)),realize_trail _ _ _,fun t _ => F.far ((),t) _⟩

end DiskIsotopy

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
