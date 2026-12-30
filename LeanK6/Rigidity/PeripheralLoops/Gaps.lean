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

public import LeanK6.Rigidity.PeripheralLoops.Generate
public import LeanK6.Rigidity.PeripheralLoops.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Plane
open Paths
variable {G : Type} [Group G] (a : Bool → G)

def color (x : P) : G := if x.val.re < 0 then (a false)⁻¹ else if 1 < x.val.re then a true else 1

theorem constant {x : P} (h : clear x.val) :
    ∀ᶠ y in 𝓝 x, color a y = color a x := by
  have c : Continuous (fun p : P => p.val.re) := Complex.continuous_re.comp continuous_subtypeVal
  have l : ∀ᶠ y in 𝓝 x, y.val.re < 0 ↔ x.val.re < 0 := by
    rcases h.1.lt_or_gt with k|k
    · filter_upwards [(c.tendsto x).eventually (gt_mem_nhds k)] with y hy
      exact iff_of_true hy k
    filter_upwards [(c.tendsto x).eventually (lt_mem_nhds k)] with y hy
    exact iff_of_false (not_lt_of_ge (le_of_lt hy)) k.not_gt
  have u : ∀ᶠ y in 𝓝 x, 1 < y.val.re ↔ 1 < x.val.re := by
    rcases h.2.lt_or_gt with k|k
    · filter_upwards [(c.tendsto x).eventually (gt_mem_nhds k)] with y hy
      exact iff_of_false (not_lt_of_ge (le_of_lt hy)) k.not_gt
    filter_upwards [(c.tendsto x).eventually (lt_mem_nhds k)] with y hy
    exact iff_of_true hy k
  filter_upwards [l,u] with y hy hn
  simp only [color,hy,hn]

def value (b : Bool) (x : P) := if b then color a x else 1

def shift (x y : P) : G := if x ∈ sheet false then 1 else (color a x)⁻¹ * color a y

theorem local_shift {x : P} {b : Bool} (h : x ∈ sheet b) :
    ∀ᶠ y in 𝓝 x, shift a x y = (value a b x)⁻¹ * value a b y := by
  cases b
  · exact Eventually.of_forall fun _ => by simp [shift,h,value]
  by_cases e : x ∈ sheet false
  · filter_upwards [constant a (both.mp ⟨e,h⟩)] with y hy
    simp [shift,e,value,hy]
  exact Eventually.of_forall fun _ => by simp [shift,e,value]

def steps : Step P G where
  val := shift a
  germ x := by
    obtain ⟨b,h⟩ := cover x
    have e := local_shift a h
    filter_upwards [e,eventually_eventually_nhds.mpr e,(open_sheet b).mem_nhds h] with y i j k
    filter_upwards [j,local_shift a k] with z hz h'
    rw [i,hz,h',mul_assoc,mul_inv_cancel_left]

theorem flat {x y : P} (p : Path x y) {b : Bool} (h : ∀ t, p t ∈ sheet b) :
    (steps a).Flat p (value a b ∘ p) := by
  intro t
  filter_upwards [(p.continuous.tendsto t).eventually (local_shift a (h t))] with u hu
  change value a b (p u) = value a b (p t) * shift a (p t) (p u)
  rw [hu,mul_inv_cancel_left]

theorem read_reach {x : P} {b : Bool} (h : x ∈ sheet b) :
    result (steps a) (reach h) = value a b x := by
  let q := PathConnectedSpace.somePath (⟨center,centered b⟩ : ↥(sheet b)) ⟨x,h⟩
  let p : Path center x := q.map (includeSheet b).continuous
  have e : reach h = walk p := rfl
  have v : value a b center = 1 := by cases b <;> norm_num [value,color,center]
  rw [e,result_walk,read_of _ _ (flat a p (b:=b) (fun t => (q t).property))]
  simp only [Function.comp_apply,p.source,p.target,v,inv_one,one_mul]

theorem read_switch {x : P} (h : clear x.val) :
    representation (steps a) center (switch h) = (color a x)⁻¹ := by
  have e : switch h ≫ reach (both.mpr h).2 = reach (both.mpr h).1 := by
    rw [switch,Category.assoc,Groupoid.inv_comp,Category.comp_id]
  have w := congrArg (result (steps a)) e
  rw [result_comp,read_reach,read_reach] at w
  exact eq_inv_of_mul_eq_one_left (show result (steps a) (switch h) * color a x = 1 from w)

theorem read_loop (b : Bool) : representation (steps a) center (loop b) = a b := by
  cases b
  · rw [loop,ite_eq_right (by decide : false ≠ true),read_switch]
    norm_num [color,outside]
  rw [loop,ite_eq_left rfl,map_inv,read_switch]
  norm_num [color,outside]

end Plane

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
