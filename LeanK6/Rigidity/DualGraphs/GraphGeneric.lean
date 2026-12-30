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

public import LeanK6.Rigidity.DualGraphs.GraphMarkings

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

structure Regular (T : ExpansionData z) (t : ℂ) : Prop where
  ne : t ≠ 0
  small : t ∈ ball (0 : ℂ) T.radius
  inj : Function.Injective (fun a => z a t)
  away : ∀ B : T.Component, ∀ a ∉ B.val, z a t ≠ B.property.center t

theorem regular (T : ExpansionData z) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Regular T t := by
  obtain ⟨r,hr,le,H⟩ := T.linearHomotopy
  have far : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ B : T.Component, ∀ a ∉ B.val,
      z a t ≠ B.property.center t := by
    refine Filter.eventually_all.mpr fun B => Filter.eventually_all.mpr fun a => ?_
    by_cases h : a ∈ B.val
    · exact Eventually.of_forall fun _ x => False.elim (x h)
    exact (B.property.reciprocal_extension h).2.2.mono fun _ x _ => x
  filter_upwards [far,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr)] with t h n b
  have u := ball_subset_ball le b
  refine ⟨n,u,?_,h⟩
  intro a d e
  by_contra neq
  have q := H t b n 1 ⟨zero_le_one,le_rfl⟩ neq
  change T.interpolate a 1 t ≠ T.interpolate d 1 t at q
  rw [T.interpolate_one a u,T.interpolate_one d u] at q
  exact q e

def affine (t : ℂ) (i : Fin m) := (z (R.label i) t - z R.pole t)⁻¹

def displacement (B : T.Component) (a : J) (t : ℂ) := z a t - B.property.center t

def zoom (B : T.Component) (t : ℂ) := t ^ T.splitDepth B.val

def gain (B : T.Component) (t : ℂ) :=
  if R.pole ∈ B.val then zoom B t else -(displacement B R.pole t)^2 / zoom B t

def shift (B : T.Component) (t : ℂ) :=
  if R.pole ∈ B.val then 0 else -displacement B R.pole t / zoom B t

variable {t : ℂ}

theorem zoom_ne (B : T.Component) (h : Regular T t) : zoom B t ≠ 0 :=
  pow_ne_zero _ h.ne

theorem away (h : Regular T t) (n : a ∉ B.val) : displacement B a t ≠ 0 :=
  sub_ne_zero.mpr (h.away B _ n)

theorem gain_ne (B : T.Component) (h : Regular T t) : R.gain B t ≠ 0 := by
  rw [gain]
  split
  · exact zoom_ne B h
  · rename_i q
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (away h q))) (zoom_ne B h)

theorem affine_injective (h : Regular T t) : Function.Injective (R.affine t) := by
  intro i j e
  rw [affine,affine,inv_inj,sub_left_inj] at e
  exact R.labels (h.inj e)

theorem disp_ne (B : T.Component) (i : Fin m) (h : Regular T t) :
    displacement B (R.label i) t ≠ displacement B R.pole t :=
  fun e => R.label_ne_pole i (h.inj (sub_left_inj.mp e))

theorem affine_eq (B : T.Component) (i : Fin m) (t : ℂ) :
    R.affine t i = (displacement B (R.label i) t - displacement B R.pole t)⁻¹ := by
  rw [affine,displacement,displacement,sub_sub_sub_cancel_right]

theorem coord_in (h : Regular T t) (u : a ∈ B.val) :
    B.property.coord a t = displacement B a t / zoom B t :=
  B.property.coord_inside u h.small h.ne

theorem coord_out (h : a ∉ B.val) (t : ℂ) :
    B.property.coord a t = zoom B t / displacement B a t :=
  B.property.coord_outside h _

theorem reciprocal_fraction {x y v : ℂ} (vx : x ≠ 0) (vv : v ≠ 0) :
    v/x / (1 - v/x * (y/v)) = v * (x - y)⁻¹ := by
  have eq : 1 - v/x * (y/v) = (x-y)/x := by field_simp
  rw [eq,div_div_div_cancel_right₀ vx,div_eq_mul_inv]

theorem affine_fraction {x y v : ℂ} (vy : y ≠ 0) (vv : v ≠ 0) (ne : x ≠ y) :
    x/v / (1 - x/v * (v/y)) = -y/v + (-y^2/v) * (x - y)⁻¹ := by
  have eq : 1 - x/v * (v/y) = -(x-y)/y := by field_simp; ring
  rw [eq]
  field_simp [sub_ne_zero.mpr ne]
  ring

theorem screen_formula (hi : i ∈ R.region B) (h : Regular T t) :
    R.screen B i t = R.shift B t + R.gain B t * R.affine t i := by
  rw [screen,shift,gain,R.affine_eq B]
  by_cases p : R.pole ∈ B.val
  · rw [ite_eq_left p,ite_eq_left p,zero_add]
    by_cases q : R.label i ∈ B.val
    · rw [ite_eq_left ⟨q,p⟩,coord_in h q,coord_in h p,← sub_div,inv_div,div_eq_mul_inv]
    rw [ite_eq_right (fun e => q e.1),coord_out q,coord_in h p]
    exact reciprocal_fraction (away h q) (zoom_ne B h)
  rw [ite_eq_right p,ite_eq_right p,ite_eq_right (fun e => p e.2),
    coord_in h (R.inside_of_pole_outside p hi),coord_out p]
  exact affine_fraction (away h p) (zoom_ne B h) (R.disp_ne B i h)

theorem difference (hi : i ∈ R.region B) (hj : j ∈ R.region B) (h : Regular T t) :
    R.screen B j t - R.screen B i t = R.gain B t * (R.affine t j - R.affine t i) := by
  rw [R.screen_formula hi h,R.screen_formula hj h,mul_sub,add_sub_add_left_eq_sub]

end PoleChart

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
