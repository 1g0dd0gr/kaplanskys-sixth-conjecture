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

public import LeanK6.Rigidity.FramedBraids.Curves


@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve PointCollisions
open Geo.Latitude Geo.Latitude.Ramification Filter
open scoped Topology
variable {α : Type*} (p : List α)

open Geo.Latitude Geo.Latitude.Ramification in
def markingOrdered (i : Fin p.length) (m : ℕ) : C(Arc.Rim, Ordered p.length) where
  toFun z := (Geo.origin p.length,
    Torus.cord i (Parameter.rotate (raise m ⟨z.val, z.property.1⟩)))
  continuous_toFun := continuous_const.prodMk ((Torus.cord_cont i).comp
    (Parameter.rotate_cont.comp ((raise_cont m).comp (continuous_subtypeVal.subtype_mk _))))

open Geo.Latitude Geo.Latitude.Ramification in
theorem markingOrdered_base (i : Fin p.length) (m : ℕ) :
    markingOrdered p i m Arc.unit = startPoint p.length := by
  change (Geo.origin p.length, Torus.cord i (Parameter.rotate (raise m Ramification.star))) = _
  rw [raise_star, Parameter.rotate_base, Torus.cord_base]

theorem node_rational_coordinates (x : LocalSystems.Tests p) (m : ℕ) (t : Arc.Rim) :
    (curve p x m t).1.val =
      arc p.length (leftEnd p x) (width p x) (Arc.scale.a.val * t.val^m) ∘
        (route p x).labels ∧
    ∀ i, ((curve p x m t).2 i).val =
      if inside (leftEnd p x) (width p x) ((route p x).labels i)
        then Arc.scale.a.val * t.val^m else Complex.I := by
  refine ⟨rfl,fun i => ?_⟩
  change (block p x (asFrame (Arc.param (Arc.power m t))) i).val = _
  unfold block
  split <;> rfl

theorem marking_rational_coordinates (i : Fin p.length) (m : ℕ) (t : Arc.Rim) :
    (markingOrdered p i m t).1 = Geo.origin p.length ∧
    ∀ k, ((markingOrdered p i m t).2 k).val =
      if k=i then Complex.I * t.val^m else Complex.I := by
  refine ⟨rfl,fun k => ?_⟩
  change (Torus.cord i (Parameter.rotate (raise m ⟨t.val,t.property.1⟩)) k).val = _
  unfold Torus.cord
  split <;> rfl

abbrev RawSlot (m : ℕ) := Fin m ⊕ Fin m

def rawPoint (x : Ordered p.length) : RawSlot p.length → ℂ :=
  Sum.elim x.1.val (fun i => (x.2 i).val)

def nodeRaw (x : LocalSystems.Tests p) (m : ℕ) (t : ℂ) : RawSlot p.length → ℂ :=
  Sum.elim
    (arc p.length (leftEnd p x) (width p x) (Arc.scale.a.val * t^m) ∘ (route p x).labels)
    (fun i => if inside (leftEnd p x) (width p x) ((route p x).labels i)
      then Arc.scale.a.val * t^m else Complex.I)

def markingRaw (i : Fin p.length) (m : ℕ) (t : ℂ) : RawSlot p.length → ℂ :=
  Sum.elim (Geo.origin p.length).val (fun k => if k=i then Complex.I * t^m else Complex.I)

theorem nodeRaw_eq (x : LocalSystems.Tests p) (m : ℕ) (t : Arc.Rim) :
    rawPoint p (curve p x m t) = nodeRaw p x m t.val := by
  obtain ⟨P,W⟩ := node_rational_coordinates p x m t
  funext j
  cases j with
  | inl i => exact congrFun P i
  | inr i => exact W i

theorem markingRaw_eq (i : Fin p.length) (m : ℕ) (t : Arc.Rim) :
    rawPoint p (markingOrdered p i m t) = markingRaw p i m t.val := by
  obtain ⟨P,W⟩ := marking_rational_coordinates p i m t
  funext j
  cases j with
  | inl k => exact congrArg (fun x : Conf p.length => x.val k) P
  | inr k => exact W k

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
