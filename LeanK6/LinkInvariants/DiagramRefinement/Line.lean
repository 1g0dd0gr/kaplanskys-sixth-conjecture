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

public import LeanK6.LinkInvariants.DiagramRefinement.Reclock

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {t : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

def parent (w : Vertex C (n*m)) : Vertex C n := (w.1,coarse w.2)

omit [NeZero n] [NeZero m] in
@[simp] theorem parent_joint (c : C) (k : Fin n) (j : Fin m) :
    parent (c,joint k j) = (c,k) := by simp [parent]

def Subcoordinate (x : Vertex C n → ℝ) (X : Vertex C (n*m) → ℝ) :=
  ∀ w t, coord (cycle C (n*m)) X w t = coord (cycle C n) x (parent w) (ratio (part w.2) t)

theorem subdivision_coordinates (p : MeshState C n) (m : ℕ) [NeZero m] (d : Fin 3) :
    Subcoordinate (fun i : Vertex C n => p.1 i.1 i.2 d)
      (fun w : Vertex C (n*m) => (subdivide m p).1 w.1 w.2 d) := by
  rintro ⟨c,i⟩
  obtain ⟨⟨k,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  intro t
  change coord (cycle C (n*m)) (fun w => (subdivide m p).1 w.1 w.2 d) (c,joint k j) t =
    coord (cycle C n) (fun i => p.1 i.1 i.2 d) (parent (c,joint k j)) (ratio (part (joint k j)) t)
  rw [parent_joint,part_joint,← blend_coord,← blend_coord]
  exact congrArg (fun z : E3 => z d) (divide_edge _ _ _ _)

variable {x y : Vertex C n → ℝ} {X Y : Vertex C (n*m) → ℝ} {w : Vertex C (n*m)}

theorem ratio_inner (j : Fin m) (a : r ∈ Ioo (0 : ℝ) 1) : ratio j r ∈ Ioo (0 : ℝ) 1 := by
  have g : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (by positivity) a.1) g,(ratio_strict j (Ioo_subset_Ico_self a)).2⟩

namespace Subcoordinate
variable (h : Subcoordinate y Y) (u : Heights (cycle C n) y)
include h

theorem change (w : Vertex C (n*m)) :
    Y (cycle C (n*m) w) - Y w =
      (ratio (part w.2) 1 - ratio (part w.2) 0) * (y (cycle C n (parent w)) - y (parent w)) := by
  have a := h w 0
  have b := h w 1
  simp [coord] at a b
  rw [a,b]
  ring

theorem orient (w : Vertex C (n*m)) : up (cycle C (n*m)) Y w = up (cycle C n) y (parent w) := by
  unfold LinkPosition.up
  congr 1
  apply propext
  rw [← sub_pos, h.change, mul_pos_iff_of_pos_left (sub_pos.mpr (ratio_lt _)),sub_pos]

include u

theorem heights : Heights (cycle C (n*m)) Y := by
  constructor
  intro w eq
  have e := sub_eq_zero.mpr eq.symm
  rw [h.change] at e
  exact mul_ne_zero (sub_ne_zero.mpr (ratio_lt _).ne') (sub_ne_zero.mpr (u.edge _).symm) e

theorem line (f : Subcoordinate x X) (w : Vertex C (n*m)) (t : ℝ) :
    edgeAt (cycle C (n*m)) X Y w t = edgeAt (cycle C n) x y (parent w) t := by
  have a := coord_height ((h.heights u).edge w) t
  rw [h w] at a
  rw [← coord_fraction,f w,← edgeAt_coord (u.edge _) x,a]

theorem covered (e : Free Y t) (i : Vertex C n) :
    Active (cycle C n) y i t ↔ ∃ w, Active (cycle C (n*m)) Y w t ∧ parent w = i := by
  rw [active_iff_coord (u.edge i)]
  constructor
  · rintro ⟨s,hs,mx⟩
    obtain ⟨j,r,hr,q⟩ := cover_time m (Ioo_subset_Ico_self hs)
    let w := (i.1,joint i.2 j)
    have g : parent w = i := parent_joint ..
    have a : coord (cycle C (n*m)) Y w r = t := by
      rw [h w,g,show part w.2 = j from part_joint ..]
      rw [q] at mx
      exact mx
    refine ⟨w,(active_iff_coord ((h.heights u).edge _)).mpr ⟨r,⟨?_,hr.2⟩,a⟩,g⟩
    exact hr.1.lt_of_ne fun z => e w (by rw [← z] at a; simpa [coord] using a)
  rintro ⟨w,d,rfl⟩
  obtain ⟨r,hr,g⟩ := (active_iff_coord ((h.heights u).edge _)).mp d
  rw [h w] at g
  exact ⟨_,ratio_inner _ hr,g⟩

end Subcoordinate

end LeanK6.Divisibility.Refinement
end

