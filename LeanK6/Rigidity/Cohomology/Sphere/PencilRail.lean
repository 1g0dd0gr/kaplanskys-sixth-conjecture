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

public import LeanK6.Rigidity.Cohomology.Geometry.MerBased

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Holonomy of a rectangular loop in an ordered affine family

On the lower edge the labels occur in reverse initial order.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Pencil
open LeanK6.ColoredSpheres.Braid DiskBraids Sphere.Geo Sphere.Geo.Sheet Atlas
open scoped unitInterval
set_option maxHeartbeats 550000
variable {m : ℕ}

abbrev Rail := {z : ℂ // z.im ≠ 0 ∨ z.re = 1 ∨ z.re = -1}
namespace Rail

def a : Rail := ⟨⟨1,1⟩,.inr (.inl rfl)⟩
def b : Rail := ⟨⟨-1,1⟩,.inr (.inr rfl)⟩
def c : Rail := ⟨⟨-1,-1⟩,.inr (.inr rfl)⟩
def d : Rail := ⟨⟨1,-1⟩,.inr (.inl rfl)⟩

def h (u : I) : ℝ := 1-2*u.val
@[simp] theorem h_zero : h 0 = 1 := by simp [h]
@[simp] theorem h_one : h 1 = -1 := by simp [h];norm_num

def north : Path a b where
  toFun u := ⟨⟨h u,1⟩,.inl one_ne_zero⟩
  source' := Subtype.ext (Complex.ext h_zero rfl)
  target' := Subtype.ext (Complex.ext h_one rfl)
  continuous_toFun := by apply Continuous.subtype_mk;unfold h;apply PointCollisions.Scale.planar <;>fun_prop

def west : Path b c where
  toFun u := ⟨⟨-1,h u⟩,.inr (.inr rfl)⟩
  source' := Subtype.ext (Complex.ext rfl h_zero)
  target' := Subtype.ext (Complex.ext rfl h_one)
  continuous_toFun := by apply Continuous.subtype_mk;unfold h;apply PointCollisions.Scale.planar <;>fun_prop

def south : Path c d where
  toFun u := ⟨⟨-h u,-1⟩,.inl (neg_ne_zero.mpr one_ne_zero)⟩
  source' := Subtype.ext (Complex.ext (congrArg Neg.neg h_zero) rfl)
  target' := Subtype.ext (Complex.ext ((congrArg Neg.neg h_one).trans (neg_neg _)) rfl)
  continuous_toFun := by apply Continuous.subtype_mk;unfold h;apply PointCollisions.Scale.planar <;>fun_prop

def east : Path d a where
  toFun u := ⟨⟨1,-h u⟩,.inr (.inl rfl)⟩
  source' := Subtype.ext (Complex.ext rfl (congrArg Neg.neg h_zero))
  target' := Subtype.ext (Complex.ext rfl ((congrArg Neg.neg h_one).trans (neg_neg _)))
  continuous_toFun := by apply Continuous.subtype_mk;unfold h;apply PointCollisions.Scale.planar <;>fun_prop

def square : Path a a := (north.trans west).trans (south.trans east)

theorem maximal (τ : Perm m) : inversions τ ⊆ inversions Fin.revPerm := by
  intro p hp
  have h' := ((mem_invset _ _).mp hp).1
  rw [mem_invset,Fin.revPerm_symm,Fin.revPerm_apply,Fin.revPerm_apply,Fin.rev_lt_rev]
  exact ⟨h',h'⟩

theorem cancel_rev (τ : Perm m) :
    (Sphere.Geo.positive (Fin.revPerm⁻¹ * τ))⁻¹ * Sphere.Geo.positive Fin.revPerm⁻¹ =
      Sphere.Geo.positive τ⁻¹ := by
  have e : (Fin.revPerm : Perm m)⁻¹ = Fin.revPerm := rfl
  rw [e,positive.extend (maximal (Fin.revPerm * τ)),inv_mul_cancel_left,mul_inv_rev,
    inv_mul_cancel_right]

variable {f : Rail → Conf m} (hf : Continuous f) (τ : Perm m)
    (hu : ∀ z : Rail, 0 < z.val.im → f z ∈ area (vertical m))
    (hd : ∀ z : Rail, z.val.im < 0 → permute Fin.revPerm (f z) ∈ area (vertical m))
    (hr : ∀ z : Rail, z.val.re = 1 → f z ∈ area (horizontal m))
    (hl : ∀ z : Rail, z.val.re = -1 → permute τ (f z) ∈ area (horizontal m))

include hu hr hl in
theorem upper_edge : (atlas m).T (north.map ((full m).cont.comp hf)) = Sphere.Geo.positive τ := by
  rw [Charts.in_chart _ _ (vertical m) (fun u => down (hu (north u) zero_lt_one)),Charts.val]
  change (gauge (vertical m) (q (f a)))⁻¹ * gauge (vertical m) (q (f b)) = _
  rw [gauge_q (hu a zero_lt_one),gauge_q (hu b zero_lt_one),
    sorted (x:=f a) (g:=1) (hr a rfl),sorted (hl b rfl),positive.one,inv_one,one_mul]

include hd hr hl in
theorem lower_edge : (atlas m).T (south.map ((full m).cont.comp hf)) = Sphere.Geo.positive τ⁻¹ := by
  have h' : (-1:ℝ)<0 := neg_lt_zero.mpr one_pos
  rw [Charts.in_chart _ _ (vertical m) (fun u => down' Fin.revPerm (hd (south u) h')),Charts.val]
  change (gauge (vertical m) (q (f c)))⁻¹ * gauge (vertical m) (q (f d)) = _
  rw [PointCollisions.reindexed _ (hd c h'),PointCollisions.reindexed _ (hd d h'),
    sorted (hl c rfl),sorted (x:=f d) (g:=1) (hr d rfl),mul_one,cancel_rev]

include hu hd hr hl in
theorem read : (atlas m).T (square.map ((full m).cont.comp hf)) =
    Sphere.Geo.positive τ * Sphere.Geo.positive τ⁻¹ := by
  have hw : (atlas m).T (west.map ((full m).cont.comp hf)) = 1 :=
    PointCollisions.clear_path _ (fun u => down' τ (hl (west u) rfl))
  have he : (atlas m).T (east.map ((full m).cont.comp hf)) = 1 :=
    PointCollisions.clear_path _ (fun u => down (hr (east u) rfl))
  rw [square,Path.map_trans,Path.map_trans,Path.map_trans,Charts.read_trans,
    Charts.read_trans,Charts.read_trans,upper_edge hf τ hu hr hl,hw,lower_edge hf τ hd hr hl,
    he,mul_one,mul_one]

end Rail
end LeanK6.PeriodMaps.Pencil
