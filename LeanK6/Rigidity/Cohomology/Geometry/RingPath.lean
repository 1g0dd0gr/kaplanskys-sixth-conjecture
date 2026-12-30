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

public import LeanK6.Rigidity.Cohomology.Atlas.Products

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Replace the two abstract slit channels by explicit three-edge paths
so the sector changes can be evaluated exactly. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open scoped unitInterval
namespace PointCollisions.Scale

theorem planar {f g : I → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => Complex.mk (f u) (g u)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

end PointCollisions.Scale

namespace Latitude
open Atlas Punctures PointCollisions

abbrev Needle := ↥punctured


open scoped unitInterval
variable (p : ℝ)

def hiPoint : Needle := ⟨⟨p,1⟩,fun e => one_ne_zero (congrArg Complex.im e)⟩
def loPoint : Needle := ⟨⟨p,-1⟩,fun e => neg_ne_zero.mpr one_ne_zero (congrArg Complex.im e)⟩

def enter : Path one.upper (hiPoint p) where
  toFun u := ⟨⟨p*u.val,1⟩,fun e => one_ne_zero (congrArg Complex.im e)⟩
  source' := Subtype.ext (Complex.ext (mul_zero _) rfl)
  target' := Subtype.ext (Complex.ext (mul_one _) rfl)
  continuous_toFun := by apply Continuous.subtype_mk; apply Scale.planar <;> fun_prop

def exit : Path one.lower (loPoint p) where
  toFun u := ⟨⟨p*u.val,-1⟩,fun e => neg_ne_zero.mpr one_ne_zero (congrArg Complex.im e)⟩
  source' := Subtype.ext (Complex.ext (by simp [Slits.lower]) rfl)
  target' := Subtype.ext (Complex.ext (mul_one _) rfl)
  continuous_toFun := by apply Continuous.subtype_mk; apply Scale.planar <;> fun_prop

def traverse (hp : p ≠ 0) : Path (hiPoint p) (loPoint p) where
  toFun u := ⟨⟨p,1-2*u.val⟩,fun e => hp (congrArg Complex.re e)⟩
  source' := Subtype.ext (Complex.ext rfl (by simp [hiPoint]))
  target' := Subtype.ext (Complex.ext rfl (by norm_num [loPoint]))
  continuous_toFun := by apply Continuous.subtype_mk; apply Scale.planar <;> fun_prop

def door (hp : p ≠ 0) : Path one.upper one.lower :=
  ((enter p).trans (traverse p hp)).trans (exit p).symm

theorem door_in (hp : p ≠ 0) (i : Option Unit) (hi : p ∈ rays i) :
    range (door p hp) ⊆ one.U i := by
  rw [door,Path.trans_range,Path.trans_range,Path.symm_range]
  exact union_subset (union_subset
    (range_subset_iff.mpr (fun _ => Or.inl (show (1:ℝ) ≠ 0 from one_ne_zero)))
    (range_subset_iff.mpr (fun _ => Or.inr hi)))
    (range_subset_iff.mpr (fun _ => Or.inl (neg_ne_zero.mpr one_ne_zero)))

theorem rotation_door : rotation =
    PathClasses.loop ((door (-1) (neg_ne_zero.mpr one_ne_zero)).trans
      (door 1 one_ne_zero).symm) := by
  obtain ⟨hn⟩ := one.simple (some ()) _ _ (one.channel_image _)
    (door_in (-1) (neg_ne_zero.mpr one_ne_zero) _ (by norm_num [rays]))
  obtain ⟨hp⟩ := one.simple none _ _ (one.channel_image _)
    (door_in 1 one_ne_zero _ (by norm_num [rays]))
  exact PathClasses.hom (hn.hcomp hp.symm₂)

namespace Block

def ringPath : Path one.upper one.upper :=
  (door (-1) (neg_ne_zero.mpr one_ne_zero)).trans (door 1 one_ne_zero).symm

end Block

end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
