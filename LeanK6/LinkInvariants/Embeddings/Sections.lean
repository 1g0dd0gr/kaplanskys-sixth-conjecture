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
public import LeanK6.LinkInvariants.Embeddings.Sweep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set

variable [NeZero n] {v : C → Fin n → E3} {i j : Vertex C n} {h t u : ℝ}

def point (v : C → Fin n → E3) (i : Vertex C n) (u : ℝ) : E3 :=
  blend (v i.1 i.2) (v i.1 (i.2 + 1)) u

def AtHeight (v : C → Fin n → E3) (i : Vertex C n) (h t : ℝ) : Prop :=
  t ∈ Ioo 0 1 ∧ point v i t 1 = h

theorem point_coord (v : C → Fin n → E3) (i : Vertex C n) (t : ℝ) (d : Fin 3) :
    point v i t d = coord (cycle C n) (fun j => v j.1 j.2 d) i t :=
  blend_coord v i.1 i.2 t d

theorem point_x (v : C → Fin n → E3) (i : Vertex C n) (t : ℝ) :
    point v i t 0 = coord (cycle C n) (xCoord v) i t :=
  point_coord v i t 0

theorem point_y (v : C → Fin n → E3) (i : Vertex C n) (t : ℝ) :
    point v i t 1 = coord (cycle C n) (yCoord v) i t :=
  point_coord v i t 1

theorem point_z (v : C → Fin n → E3) (i : Vertex C n) (t : ℝ) :
    point v i t 2 = coord (cycle C n) (zCoord v) i t :=
  point_coord v i t 2

theorem Polygon.diff (p : Polygon v) (i : Vertex C n) :
    yCoord v i ≠ yCoord v (cycle C n i) := p.regular.inj.ne (p.short.step i)

theorem AtHeight.coord_eq (a : AtHeight v i h t) :
    coord (cycle C n) (yCoord v) i t = h := (point_y v i t).symm.trans a.2

theorem AtHeight.parameter (a : AtHeight v i h t) (p : Polygon v) :
    t = fraction (cycle C n) (yCoord v) i h := by
  rw [← a.coord_eq,fraction_coord (p.diff i)]

theorem AtHeight.x (a : AtHeight v i h t) (p : Polygon v) :
    point v i t 0 = edgeAt (cycle C n) (xCoord v) (yCoord v) i h := by
  rw [point_x,a.parameter p,coord_fraction]

theorem AtHeight.z (a : AtHeight v i h t) (p : Polygon v) :
    point v i t 2 = edgeAt (cycle C n) (zCoord v) (yCoord v) i h := by
  rw [point_z,a.parameter p,coord_fraction]

theorem Polygon.active_iff (p : Polygon v) :
    Active (cycle C n) (yCoord v) i h ↔ ∃! t, AtHeight v i h t := by
  rw [active_iff_coord (p.diff i)]
  constructor
  · rintro ⟨t,ht,eq⟩
    have a : AtHeight v i h t := ⟨ht,(point_y v i t).trans eq⟩
    exact ⟨t,a,fun _ b => (b.parameter p).trans (a.parameter p).symm⟩
  · rintro ⟨t,a,_⟩
    exact ⟨t,a.1,a.coord_eq⟩

theorem Polygon.hit_iff (p : Polygon v) :
    Hit (cycle C n) (xCoord v) (yCoord v) i j h ↔ i ≠ j ∧
      ∃ t u, AtHeight v i h t ∧ AtHeight v j h u ∧ point v i t 0 = point v j u 0 := by
  constructor
  · intro H
    obtain ⟨t,a,_⟩ := p.active_iff.mp H.first
    obtain ⟨u,b,_⟩ := p.active_iff.mp H.second
    exact ⟨H.ne,t,u,a,b,(a.x p).trans (H.equal.trans (b.x p).symm)⟩
  · rintro ⟨ne,t,u,a,b,e⟩
    rw [hit_iff_coord p.regular p.short]
    exact ⟨ne,t,a.1,u,b.1,a.coord_eq,b.coord_eq,
      (point_x v i t).symm.trans (e.trans (point_x v j u))⟩

variable [Finite C] {p : Polygon v} {es : List (Event (Vertex C n))}

theorem Sweep.cut (a : Sweep p es)
    (g : ¬Critical (cycle C n) (xCoord v) (yCoord v) h) :
    ∃ pre post state, es = pre ++ post ∧
      (∀ e ∈ pre, e.height < h) ∧ (∀ e ∈ post, h < e.height) ∧
      Runs [] pre state ∧ Runs state post [] ∧
      (∀ i, i ∈ state ↔ ∃! t, AtHeight v i h t) ∧
      state.Pairwise (fun i j => ∀ t u, AtHeight v i h t → AtHeight v j h u →
        point v i t 0 < point v j u 0) := by
  obtain ⟨pre,post,state,he,h₁,h₂,l,r,a⟩ := a.trace.slice g
  refine ⟨pre,post,state,he,h₁,h₂,l,r,fun i => (a.mem i).trans p.active_iff,?_⟩
  apply a.sorted.imp
  intro i j lt t u ai aj
  rw [ai.x p,aj.x p]
  exact lt

theorem Sweep.cross {e : Event (Vertex C n)} {over : Bool} (a : Sweep p es)
    (he : e ∈ es) (eq : e.move = .cross i j over)
    (ai : AtHeight v i e.height t) (aj : AtHeight v j e.height u) :
    point v i t 0 = point v j u 0 ∧
      if over then point v j u 2 < point v i t 2 else point v i t 2 < point v j u 2 := by
  have action := (a.trace.sound e he).action
  rw [eq] at action
  cases action with
  | cross _ _ _ H =>
    rw [ai.x p,aj.x p,ai.z p,aj.z p]
    exact ⟨H.equal,a.depth e he i j over eq⟩

theorem Sweep.cross_event (a : Sweep p es) (ne : i ≠ j) (ai : AtHeight v i h t)
    (aj : AtHeight v j h u) (eq : point v i t 0 = point v j u 0) :
    ∃! e, e ∈ es ∧ e.height = h ∧
      ∃ k l over, e.move = .cross k l over ∧ EdgeEq i j k l := by
  have H := p.hit_iff.mpr ⟨ne,t,u,ai,aj,eq⟩
  obtain ⟨e,⟨he,ht,k,l,over,hm,hij,_⟩,_⟩ := a.trace.crossing p.regular p.short H
  exact ⟨e,⟨he,ht,k,l,over,hm,hij⟩,fun _ he' =>
    a.trace.eq_of_height_eq he'.1 he (he'.2.1.trans ht.symm)⟩

end LeanK6.Divisibility.Spatial
end

