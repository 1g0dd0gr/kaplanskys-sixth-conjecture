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

public import LeanK6.Moduli.MarkedSpheres.Families

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m} {x : Stable m r} {S : Cluster m} {i j k a b : Fin m}

def ByComponent (C : Tree m) (g : Gauge m r) : Prop :=
  ∀ {S i j a b}, C.Fork S i j → C.Fork S a b → g.val i j = g.val a b

theorem common_factor (e : project x = C.coord) {g : Gauge m r} (fix : rotate g x = x)
    (f : C.Fork S i j) (h : C.Fork S i k) : g.val i j = g.val i k := by
  obtain ⟨u,hu⟩ := Branches.exists_coord e
  have t := congrArg (fun p : Stable m r => p.val i j k) fix
  change scale ((g.val i j).val / (g.val i k).val) (x.val i j k) = x.val i j k at t
  rw [hu,Branches.formula u h,ite_eq_left f.right,scale_coe,OnePoint.coe_eq_coe] at t
  have a := (u S h.vertex).nonzero f
  have b := (u S h.vertex).nonzero h
  have eq : ((g.val i j).val / (g.val i k).val : ℂˣ) = 1 :=
    Units.ext (mul_right_cancel₀ (div_ne_zero a b) (t.trans (one_mul _).symm))
  exact Subtype.ext (div_eq_one.mp eq)

theorem constant_phase (e : project x = C.coord) {g : Gauge m r} (fix : rotate g x = x) :
    ByComponent C g := by
  intro S i j a b f h
  rcases ne_or_eq (C.point S i) (C.point S a) with ne|eq
  · have t : C.Fork S i a := ⟨f.vertex,f.left,h.left,ne⟩
    exact (common_factor e fix f t).trans ((g.property i a).trans (common_factor e fix t.symm h))
  have t : C.Fork S i b := ⟨f.vertex,f.left,h.right,eq ▸ h.split⟩
  exact (common_factor e fix f t).trans ((g.property i b).trans
    ((common_factor e fix t.symm h.symm).trans (g.property b a)))

theorem fix_of_constant (e : project x = C.coord) {g : Gauge m r} (constant : ByComponent C g) :
    rotate g x = x := by
  obtain ⟨B,hB⟩ := Branches.exists_coord e
  refine Subtype.ext ?_
  change move g x.val = x.val
  rw [hB]
  funext i k j
  by_cases h : i = j
  · subst j
    simp [move,Branches.coord]
  have f := C.fork h
  rw [move,Branches.formula B f]
  by_cases hk : k ∈ C.join i j
  · rw [ite_eq_left hk]
    rcases ne_or_eq (C.point (C.join i j) i) (C.point (C.join i j) k) with ne|eq
    · have t : C.Fork (C.join i j) i k := ⟨f.vertex,f.left,hk,ne⟩
      rw [constant t f,div_self',scale_one]
    rw [(B _ _).vanishes f.left hk eq,zero_div,scale_coe,mul_zero]
  rw [ite_eq_right hk,scale_infty]

theorem stabilizes (e : project x = C.coord) (g : Gauge m r) :
    g ∈ MulAction.stabilizer (Gauge m r) x ↔ ByComponent C g :=
  ⟨constant_phase e,fix_of_constant e⟩

namespace Tree

abbrev Vertex (C : Tree m) := ↥C.vertices
abbrev Weights (C : Tree m) (r : ℕ) := (C.Vertex → Phase r) × (Fin m → Phase r)

variable (C) (r)

def install : C.Weights r →* Gauge m r where
  toFun w := ⟨fun i j => if h : i ≠ j then w.1 ⟨_,(C.fork h).vertex⟩ else w.2 i,by
    intro i j
    by_cases h : i = j
    · rw [h]
    simp only [dite_eq_left (show i ≠ j from h),dite_eq_left (Ne.symm h)]
    exact congrArg w.1 (Subtype.ext (C.join_symm i j))⟩
  map_one' := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    change (if h : i ≠ j then (1 : C.Weights r).1 ⟨_,(C.fork h).vertex⟩ else (1 : C.Weights r).2 i) = _
    split <;> rfl
  map_mul' w v := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    by_cases h : i = j
    · subst j
      simp
    simp [h]

end Tree

end LeanK6.Divisibility.Moduli
end
