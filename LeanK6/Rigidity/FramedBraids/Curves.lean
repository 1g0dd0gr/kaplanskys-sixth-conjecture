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

public import LeanK6.Rigidity.FramedBraids.Disk
public import LeanK6.Rigidity.Cohomology.Geometry.MerAccess
public import LeanK6.Rigidity.Cohomology.Sphere.ChartAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Based test curves for collision twists and marking rotations -/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace Latitude
open Atlas Punctures PointCollisions Sheet

open Filter
open scoped unitInterval
variable {n : ℕ}

namespace Parameter
open Ramification Atlas.PathClasses

theorem axis_loop (j : Fin n) :
    aim (Torus.cord_cont j) (Torus.cord_base j) rotation = loop (Torus.circular j) := by
  rw [rotation_door,aim_loop]
  congr 1
  exact Path.ext (funext fun t => (Torus.circular_apply j t).symm)

end Parameter
end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

open LeanK6.ColoredSpheres.Braid
open Atlas Atlas.Punctures Geo Geo.PointCollisions Geo.Latitude Geo.Latitude.Ramification
open LocalSystems.Arithmetic.Curve
open scoped unitInterval
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {α : Type*} (p : List α)
/-- Multiply just the chosen frame by the parameter raised to degree d.
All maps here are induced by continuous maps of based spaces. -/
def markTest (d : Fin p.length → ℕ) (i : Fin p.length) :
    FundamentalGroup Needle Ramification.star →* Γ p :=
  (push (fiber_cont p) (Torus.base _)).comp
    ((aim (Torus.cord_cont i) (Torus.cord_base i)).comp
      ((aim Parameter.rotate_cont Parameter.rotate_base).comp
        (aim (raise_cont (d i)) (raise_star (d i)))))

theorem markTest_value (d : Fin p.length → ℕ) (i : Fin p.length) :
    markTest p d i (PathClasses.loop unitLoop) = mark p i ^ d i := by
  change push (fiber_cont p) (Torus.base _)
    (aim (Torus.cord_cont i) (Torus.cord_base i)
      (aim Parameter.rotate_cont Parameter.rotate_base
        (aim (raise_cont (d i)) (raise_star (d i)) (PathClasses.loop unitLoop)))) = _
  rw [raise_loop, map_pow, Parameter.positive, map_pow, Parameter.axis_loop,
    ← Torus.wind_axis, map_pow, fiber_wind]
  rfl

theorem sees_marks (d : Fin p.length → ℕ) (hd : ∀ i, d i ≠ 0) :
    Cochain.Sees (Set.range (mark p)) (markTest p d) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨i, PathClasses.loop unitLoop, 1, d i, hd i, ?_⟩
  rw [one_mul, inv_one, mul_one, markTest_value]

variable (x : LocalSystems.Tests p)
/-- Both components use the same rational parameter. On the moving
block the frame is the derivative of multiplication by the smoothing
coordinate. Off the block the frame stays fixed. -/
def curve (m : ℕ) (z : Arc.Rim) : Ordered p.length :=
  framedEntry p x (Arc.param (Arc.power m z))

theorem curve_cont (m : ℕ) : Continuous (curve p x m) :=
  (framedEntry_cont p x).comp (Arc.param_cont.comp (Arc.power_cont m))

theorem curve_base (m : ℕ) : curve p x m Arc.unit = framedEntry p x Arc.scale.a := by
  rw [curve, Arc.power_one, Arc.initial]

variable (d : LocalSystems.Tests p → ℕ)

def nodeTest (k : LocalSystems.Tests p) : FundamentalGroup Arc.Rim Arc.unit →* Γ p :=
  (push (deck p).cont (startPoint p.length)).comp
    ((back (approach p k)).toMonoidHom.comp
      (aim (curve_cont p k (d k)) (curve_base p k (d k))))

theorem nodeTest_value :
    nodeTest p d x (PathClasses.loop Arc.boundary) = nodeLift p x ^ d x := by
  have h : aim (curve_cont p x (d x)) (curve_base p x (d x)) (PathClasses.loop Arc.boundary) =
      PathClasses.loop (Arc.scale.square.symm.map (framedEntry_cont p x)) ^ d x := by
    have e := congrArg (push (framedEntry_cont p x) Arc.scale.a) (Arc.winds (d x))
    rw [map_pow, push_loop, push_loop] at e
    rw [aim_loop]
    exact e
  change push (deck p).cont (startPoint p.length) (back (approach p x)
    (aim (curve_cont p x (d x)) (curve_base p x (d x)) (PathClasses.loop Arc.boundary))) = _
  rw [h, map_pow, back_loop, map_pow, framed_image]

theorem sees_nodes (hd : ∀ k, d k ≠ 0) :
    Cochain.Sees (Set.range (nodeLift p)) (nodeTest p d) := by
  rintro _ ⟨k, rfl⟩
  refine ⟨k, PathClasses.loop Arc.boundary, 1, d k, hd k, ?_⟩
  rw [one_mul, inv_one, mul_one, nodeTest_value]

/-- A singleton in the finite test list has a uniquely labeled moving coordinate. This
computes its framed image, allowing ramification. -/
theorem singleton_node (h : width p x = 1) :
    ∃ i : Fin p.length, nodeLift p x = (mark p i)⁻¹ ∧ mark p i ≠ 1 ∧
      nodeTest p d x (PathClasses.loop Arc.boundary) = (mark p i)⁻¹ ^ d x := by
  have len : leftEnd p x + width p x ≤ p.length := x.2.property
  let j : Fin p.length := ⟨leftEnd p x, by omega⟩
  let i := (route p x).labels.symm j
  have hi (k : Fin p.length) :
      inside (leftEnd p x) (width p x) ((route p x).labels k) ↔ k = i := by
    rw [show k = i ↔ (route p x).labels k = j from
      ((route p x).labels.apply_eq_iff_eq_symm_apply).symm, Fin.ext_iff]
    change (leftEnd p x ≤ _ ∧ _ < leftEnd p x + width p x) ↔ _ = leftEnd p x
    omega
  have hz : winding p x = Torus.axis i := by
    funext k
    by_cases e : k = i
    · rw [winding, ite_eq_left ((hi k).mpr e), e, Torus.axis, Pi.mulSingle_eq_same]
    · rw [winding, ite_eq_right (mt (hi k).mp e), Torus.axis, Pi.mulSingle_eq_of_ne e]
  have he : LocalSystems.node p x = 1 := by
    apply Subtype.ext
    change x.1.out⁻¹ * DiskBraids.twist p.length (leftEnd p x) (width p x) * x.1.out = 1
    simp [h, DiskBraids.twist, DiskBraids.under, DiskBraids.over]
  have hn : nodeLift p x = (mark p i)⁻¹ := by
    rw [nodeLift, corrected, he, hz, map_one, one_mul]
    rfl
  exact ⟨i, hn, mark_ne_one p i, by rw [nodeTest_value, hn]⟩

theorem around_refl {Y : Type*} [TopologicalSpace Y] {y : Y} (a : Path y y) :
    around (Path.refl y) a = PathClasses.loop a := by
  rw [around, PathClasses.trans, PathClasses.trans, PathClasses.symm, PathClasses.refl]
  simp

theorem shrink_loop {v : Arc.Rim} (a : Path Arc.unit v) (b : Path Arc.unit Arc.unit) :
    ∃ (s : Path Arc.unit (Arc.pair (v, Arc.unit)))
      (u : Path (Arc.pair (v, Arc.unit)) (Arc.pair (v, Arc.unit))),
      around s u = PathClasses.loop b ∧ ∀ t, u t = Arc.pair (v, b t) := by
  let f := a.prod (Path.refl Arc.unit)
  let g := (Path.refl v).prod b
  refine ⟨(f.map Arc.pair_cont).cast (Arc.pair_left _).symm rfl,
    g.map Arc.pair_cont, ?_, fun _ => rfl⟩
  have h : aim Arc.pair_cont (Arc.pair_left Arc.unit) (around f g) = PathClasses.loop b := by
    unfold f g
    rw [around_prod, ← back_loop, PathClasses.refl, map_one, around_refl,
      ← PathClasses.refl Arc.unit, PathClasses.prod_loop, Arc.pair_loop, PathClasses.refl, one_mul]
  rw [around, aim_loop, Path.map_trans, Path.map_trans, ← Path.map_symm] at h
  exact h

theorem small_loop (b : Path Arc.unit Arc.unit) {δ : ℝ} (hd : 0 < δ) :
    ∃ (v : Arc.Rim) (a : Path Arc.unit v) (u : Path v v),
      around a u = PathClasses.loop b ∧ ∀ t, ‖(u t).val‖ ≤ δ := by
  let r := min δ 1
  have hr : 0 < r := lt_min hd one_pos
  have h1 : r ≤ 1 := min_le_right _ _
  let f (t : I) := 1 - t.val * (1 - r)
  have hp (t : I) : 0 < f t := by
    have e := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr h1)
    unfold f
    linarith
  have hb (t : I) : f t ≤ 1 :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr h1))
  let w (t : I) : Arc.Rim := ⟨(f t : ℂ), Complex.ofReal_ne_zero.mpr (hp t).ne', by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp t)]
    exact hb t⟩
  let a : Path Arc.unit (w 1) := {
    toFun := w
    continuous_toFun := by apply Continuous.subtype_mk; unfold f; fun_prop
    source' := Subtype.ext (by simp [w, f, Arc.unit])
    target' := rfl }
  obtain ⟨s, u, h, hu⟩ := shrink_loop a b
  refine ⟨_, s, u, h, fun t => ?_⟩
  rw [hu]
  change ‖(f 1 : ℂ) * (b t).val‖ ≤ δ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp 1),
    show f 1 = r by simp [f]]
  exact (mul_le_of_le_one_right hr.le (b t).property.2).trans (min_le_left _ _)

def unitCircle : Path Arc.unit Arc.unit where
  toFun u := ⟨(unitLoop u).val, (unitLoop u).property, by
    change ‖(phase (Block.ringPath u) : ℂ)‖ ≤ 1
    exact (Circle.norm_coe _).le⟩
  continuous_toFun := unitLoop.continuous.subtype_val.subtype_mk _
  source' := Subtype.ext (congrArg (fun z : Needle => z.val) unitLoop.source)
  target' := Subtype.ext (congrArg (fun z : Needle => z.val) unitLoop.target)

def collisionCurve (m : ℕ) : Arc.Rim → Space p :=
  projectFramed p ∘ curve p x m

theorem collision_cont (m : ℕ) : Continuous (collisionCurve p x m) :=
  (deck p).cont.comp (curve_cont p x m)

def collisionStem (m : ℕ) : Path (basepoint p) (collisionCurve p x m Arc.unit) :=
  ((approach p x).map (deck p).cont).cast rfl (congrArg (projectFramed p) (curve_base p x m))

theorem collision_value :
    around (collisionStem p x (d x)) (Arc.boundary.map (collision_cont p x (d x))) =
      nodeLift p x ^ d x := by
  rw [← nodeTest_value]
  change _ = push (deck p).cont (startPoint p.length) (back (approach p x)
    (aim (curve_cont p x (d x)) (curve_base p x (d x)) (PathClasses.loop Arc.boundary)))
  rw [aim_loop, back_loop, push_around]
  rfl

def markingCurve (i : Fin p.length) (m : ℕ) (z : Arc.Rim) : Space p :=
  fiber p (Torus.cord i (Parameter.rotate (raise m ⟨z.val, z.property.1⟩)))

theorem marking_cont (i : Fin p.length) (m : ℕ) : Continuous (markingCurve p i m) :=
  (fiber_cont p).comp ((Torus.cord_cont i).comp (Parameter.rotate_cont.comp
    ((raise_cont m).comp (continuous_subtype_val.subtype_mk _))))

theorem marking_base (i : Fin p.length) (m : ℕ) : markingCurve p i m Arc.unit = basepoint p := by
  change fiber p (Torus.cord i (Parameter.rotate (raise m Ramification.star))) = _
  rw [raise_star, Parameter.rotate_base, Torus.cord_base]
  rfl

theorem marking_value (a : Fin p.length → ℕ) (i : Fin p.length) :
    around ((Path.refl (basepoint p)).cast rfl (marking_base p i (a i)))
      (unitCircle.map (marking_cont p i (a i))) = mark p i ^ a i := by
  rw [← markTest_value p a i]
  change _ = push (fiber_cont p) (Torus.base _)
    (aim (Torus.cord_cont i) (Torus.cord_base i)
      (aim Parameter.rotate_cont Parameter.rotate_base
        (aim (raise_cont (a i)) (raise_star (a i)) (PathClasses.loop unitLoop))))
  rw [aim_loop, aim_loop, aim_loop, push_loop, ← around_refl]
  rfl

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
end
