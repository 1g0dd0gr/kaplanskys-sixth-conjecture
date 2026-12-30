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

public import LeanK6.LinkInvariants.DiagramRefinement.Line

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LinkApprox Framing Spatial LeanK6.Statements.Links
variable {C E : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    {k : Fin n} {j : Fin m} {r : ℝ}

variable {Y : Vertex C (n*m) → ℝ} {y : Vertex C n → ℝ}

theorem parent_next_iff (hn : 3 ≤ n) (c : C) (k : Fin n) (j : Fin m) :
    parent (c,joint k j) = parent (cycle C (n*m) (c,joint k j)) ↔ j ≠ finalIndex m := by
  change parent (c,joint k j) = parent (c,joint k j + 1) ↔ _
  by_cases e : j = finalIndex m
  · subst j
    rw [joint_wrap,parent_joint,parent_joint]
    exact iff_of_false ((cycle_noShort C hn).step (c,k)) (fun u => u rfl)
  rw [joint_next _ e,parent_joint,parent_joint]
  exact iff_of_true rfl e

theorem parent_prev_iff (hn : 3 ≤ n) (c : C) (k : Fin n) (j : Fin m) :
    parent (c,joint k j) = parent ((cycle C (n*m)).symm (c,joint k j)) ↔ j ≠ 0 := by
  rw [FramingMotion.cycle_pred]
  by_cases e : j = 0
  · subst j
    rw [joint_pred,parent_joint,parent_joint]
    have u := (cycle_noShort C hn).pred (c,k)
    rw [FramingMotion.cycle_pred] at u
    exact iff_of_false u.symm (fun v => v rfl)
  rw [joint_previous _ e,parent_joint,parent_joint]
  exact iff_of_true rfl e

theorem sum_credit (hn : 3 ≤ n)
    (o : ∀ w, up (cycle C (n*m)) Y w = up (cycle C n) y (parent w))
    (K : Vertex C n → ℤ) (c : C) :
    ∑ i, credit (cycle C (n*m)) Y parent K (c,i) = ∑ i, K (c,i) := by
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  change ∑ j : Fin m, credit (cycle C (n*m)) Y parent K (c,joint k j) = _
  cases h : up (cycle C n) y (c,k) with
  | true =>
    have e (j : Fin m) : credit (cycle C (n*m)) Y parent K (c,joint k j) =
        if j = 0 then K (c,k) else 0 := by
      rw [credit,companion,o,parent_joint,h,ite_eq_left rfl]
      have g := parent_prev_iff hn c k j
      rw [parent_joint] at g
      simp only [g,ne_eq,ite_not]
    simp [e]
  | false =>
    have e (j : Fin m) : credit (cycle C (n*m)) Y parent K (c,joint k j) =
        if j = finalIndex m then K (c,k) else 0 := by
      rw [credit,companion,o,parent_joint,h,ite_eq_right Bool.false_ne_true]
      have g := parent_next_iff hn c k j
      rw [parent_joint] at g
      simp only [g,ne_eq,ite_not]
    simp [e]

variable {p : MeshState C n}

theorem divide_finer (a : Admissible p) (r : xyRegular p.1) (m : ℕ) [NeZero m] :
    Finer (cycle C n) (xCoord p.1) (yCoord p.1) (zCoord p.1) (cycle C (n*m))
      (xCoord (subdivide m p).1) (yCoord (subdivide m p).1) (zCoord (subdivide m p).1)
      parent := by
  have g := centered a.count (regular_tilted r a.count).edges a.embedded
  have f := subdivision_coordinates p m 1
  have d := f.heights g.height
  have t : Tilted (subdivide m p) := fun i => sub_ne_zero.mpr (d.edge i).symm
  have b := divide_ok a m
  exact ⟨g,centered b.count t.edges b.embedded,f.orient,
    f.line g.height (subdivision_coordinates p m 0), f.line g.height (subdivision_coordinates p m 2),
    fun _ e => f.covered g.height e⟩

end LeanK6.Divisibility.Refinement
end

