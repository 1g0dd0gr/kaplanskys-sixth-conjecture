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

public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveRepresentative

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

open LeanK6.ColoredSpheres.Braid DiskBraids Atlas

namespace Bare
variable {m : ℕ} {g h : Perm m}

abbrev Route (g : Perm m) := Path (origin m) (permute g (origin m))

def strand (a : Route g) (t : I) (i : Fin m) : ℂ := (a t).val i

def Bounded (a : Route g) : Prop := ∀ t i, (strand a t i).re + 1 ≤ (m : ℝ)

def forget (a : Route g) : Ordinary m :=
  close (full m) (origin m) ⟨g,Quotient.mk _ a⟩

def artin (a : Route g) : Disk m := Sheet.read _ (forget a)

theorem artin_ends (a : Route g) : positions m (artin a) = g := by
  rw [artin,Sheet.read_track,forget,close_track]

def thenRoute (a : Route g) (b : Route h) : Route (g*h) :=
  b.trans (a.map (permute h).continuous)

theorem artin_product (a : Route g) (b : Route h) :
    artin (thenRoute a b) = artin a * artin b := by
  rw [artin,artin,artin,forget,forget,forget,← map_mul,← close_mul,Endpoint.Route.mul_mk]
  rfl

def reverse (a : Route g) : Route g⁻¹ :=
  (a.symm.map (permute g⁻¹).continuous).cast
    (by rw [← permute_mul,mul_inv_cancel,permute_one]) rfl

theorem artin_inverse (a : Route g) : artin (reverse a) = (artin a)⁻¹ := by
  rw [artin,artin,forget,forget,close_mk,close_mk,← map_inv,← PathClasses.symm]
  apply congrArg (Sheet.read m)
  exact congrArg PathClasses.loop (Path.ext (funext fun t => q_permute g⁻¹ (a.symm t)))

theorem artin_const (m : ℕ) : artin (g := (1 : Perm m)) (Path.refl (origin m)) = 1 := by
  rw [artin,forget,close_mk]
  exact (congrArg (Sheet.read m) (PathClasses.refl _)).trans (map_one _)

theorem Bounded.product {a : Route g} {b : Route h} (ha : Bounded a) (hb : Bounded b) :
    Bounded (thenRoute a b) := by
  intro t i
  rw [strand,thenRoute,Path.trans_apply]
  split
  · exact hb _ i
  · exact ha _ (h i)

theorem Bounded.inverse {a : Route g} (ha : Bounded a) : Bounded (reverse a) :=
  fun t i => ha (unitInterval.symm t) (g⁻¹ i)

theorem bounded_const (m : ℕ) : Bounded (g := (1 : Perm m)) (Path.refl (origin m)) := by
  intro t i
  change (i.val : ℝ) + 1 ≤ (m : ℝ)
  exact_mod_cast i.isLt

open Sheet

def turn (g : Perm m) : Route g :=
  (start (across g)).trans ((start (up g)).symm.map (permute g).continuous)

theorem forget_turn (g : Perm m) : forget (turn g) = motion g := by
  let d := (chord (origin_mem _) (across g)).cast rfl (q_permute g (diagram g)).symm
  have hd : Set.range d ⊆ U (horizontal m) := chord_inside _ _
  rw [forget,close_mk,motion,bridge_eq _ _ (chord_inside (origin_mem _) (up g)) hd,
    ← PathClasses.symm,Path.trans_symm,Path.symm_symm]
  apply congrArg PathClasses.loop
  apply Path.ext
  funext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,turn,Path.trans_apply]
  split
  · rfl
  · exact q_permute _ _

theorem artin_turn (g : Perm m) : artin (turn g) = positive g := by
  rw [artin,forget_turn,motion_read]

theorem artin_edge (e : Edge m) : artin (turn e.s) = gen m e.i :=
  (artin_turn e.s).trans (positive.edge e)

def coord (i j : ℕ) : ℂ := ⟨i,j⟩

def blend (i j : ℕ) (t : I) : ℂ :=
  if t.val ≤ 1/2 then
    (1-2*t.val) • coord i i + (2*t.val) • coord i j
  else
    (2*t.val-1) • coord j j + (1-(2*t.val-1)) • coord i j

theorem turn_strand (g : Perm m) (t : I) (i : Fin m) :
    strand (turn g) t i = blend i.val (g i).val t := by
  rw [strand,turn,Path.trans_apply,blend]
  split
  · change (1-2*t.val) • coord i.val i.val +
      (2*t.val) • coord (g.symm (g i)).val (g i).val = _
    rw [Equiv.symm_apply_apply]
  · change (1-(1-(2*t.val-1))) • coord (g i).val (g i).val +
      (1-(2*t.val-1)) • coord (g.symm (g i)).val (g i).val = _
    rw [Equiv.symm_apply_apply,sub_sub_cancel]

theorem blend_self (i : ℕ) (t : I) : blend i i t = coord i i := by
  unfold blend
  split <;> rw [← add_smul] <;> simp [sub_add_cancel,add_sub_cancel]

theorem bounded_turn (g : Perm m) : Bounded (turn g) := by
  intro t i
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hj : ((g i).val : ℝ) + 1 ≤ m := by exact_mod_cast (g i).isLt
  rw [turn_strand,blend]
  split
  · simp only [coord,Complex.add_re,Complex.smul_re,smul_eq_mul]
    linarith
  · rename_i h
    simp only [coord,Complex.add_re,Complex.smul_re,smul_eq_mul]
    nlinarith [t.property.2]

end Bare

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
