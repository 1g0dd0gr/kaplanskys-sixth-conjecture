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

public import LeanK6.Rigidity.AnnularTwists.Turns

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Punctures

namespace Index

def charts : Charts Needle (Multiplicative ℤ) (Option Unit) :=
  one.charts (fun u => u.elim 1 (fun _ => Multiplicative.ofAdd (1 : ℤ)))

def over {x y : Needle} (p : Path x y) : ℤ := ((charts.T p)⁻¹).toAdd

def Good (f : I → ℂ) : Prop := Continuous f ∧ ∀ t, f t ≠ 0

variable {f g : I → ℂ}

def path (h : Good f) : Path (⟨f 0,h.2 0⟩ : Needle) (⟨f 1,h.2 1⟩ : Needle) where
  toFun t := ⟨f t,h.2 t⟩
  continuous_toFun := h.1.subtype_mk _
  source' := rfl
  target' := rfl

def ind (f : I → ℂ) : ℤ := if h : Good f then over (path h) else 0

variable {x y z : Needle}

theorem ind_path (p : Path x y) :
    ind (fun t => (p t).val) = over p := by
  have h : Good (fun t => (p t).val) :=
    ⟨continuous_subtypeVal.comp p.continuous,fun t => (p t).property⟩
  rw [ind,dite_eq_left h]
  have l := p.source
  have r := p.target
  let q := path h
  have e : ∀ t, q t = p t := fun t => rfl
  have hl : (⟨(p 0).val,h.2 0⟩ : Needle) = x := l
  have hr : (⟨(p 1).val,h.2 1⟩ : Needle) = y := r
  exact congrArg over (show q.cast hl.symm hr.symm = p from Path.ext (funext e))

theorem trans (p : Path x y) (q : Path y z) :
    over (p.trans q) = over p + over q := by
  simp only [over,Charts.read_trans,mul_inv]
  rfl

theorem symm (p : Path x y) : over p.symm = -over p := by
  simp only [over,Charts.read_symm]
  rfl

theorem loop (p : Path one.upper one.upper) :
    over p = (degree (PathClasses.loop p)).toAdd := rfl

theorem ring_ind : over Block.ringPath = 1 := by
  rw [loop,show PathClasses.loop Block.ringPath = rotation from rotation_door.symm,degree_rotation]
  rfl

theorem const (z : ℂ) : ind (fun _ => z) = 0 := by
  by_cases e : z = 0
  · exact dite_eq_right (fun h => h.2 0 e)
  change ind (fun t => ((Path.refl (⟨z,e⟩ : Needle)) t).val) = _
  rw [ind_path,over,Charts.read_refl]
  rfl

end Index

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
