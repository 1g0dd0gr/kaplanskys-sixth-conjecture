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

public import LeanK6.LinkInvariants.HeightIntervals.Rank

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

structure Controls (σ : Equiv.Perm V) (x y z : V → ℝ) (h : ℝ)
    (X Y Z : V → ℝ) (t : ℝ) : Prop where
  top : ∀ v, y v < h → Y v < t
  bottom : ∀ v, h < y v → t < Y v
  horizontal : ∀ i j, edgeAt σ x y i h < edgeAt σ x y j h → edgeAt σ X Y i t < edgeAt σ X Y j t
  vertical : ∀ i j, edgeAt σ z y i h < edgeAt σ z y j h → edgeAt σ Z Y i t < edgeAt σ Z Y j t

namespace Controls

theorem self (σ : Equiv.Perm V) (x y z : V → ℝ) (h : ℝ) : Controls σ x y z h x y z h :=
  ⟨fun _ => id,fun _ => id,fun _ _ => id,fun _ _ => id⟩

variable (q : Controls σ x y z h X Y Z t)
include q

theorem pivot (ht : Y v = t) : y v = h :=
  le_antisymm (le_of_not_gt (fun u => (q.bottom v u).ne ht.symm))
    (le_of_not_gt (fun u => (q.top v u).ne ht))

theorem touches (u : Touches σ Y t i) : Touches σ y h i := by
  have l (v : V) (e : Y v ≤ t) : y v ≤ h := le_of_not_gt (fun u => e.not_gt (q.bottom v u))
  have r (v : V) (e : t ≤ Y v) : h ≤ y v := le_of_not_gt (fun u => e.not_gt (q.top v u))
  exact u.imp (fun p => ⟨l _ p.1,r _ p.2⟩) (fun p => ⟨l _ p.1,r _ p.2⟩)

theorem active (u : Active σ y i h) : Active σ Y i t :=
  u.imp (fun p => ⟨q.top _ p.1,q.bottom _ p.2⟩) (fun p => ⟨q.top _ p.1,q.bottom _ p.2⟩)

theorem project (e : edgeAt σ X Y i t = edgeAt σ X Y j t) :
    edgeAt σ x y i h = edgeAt σ x y j h :=
  le_antisymm (le_of_not_gt (fun u => (q.horizontal _ _ u).ne e.symm))
    (le_of_not_gt (fun u => (q.horizontal _ _ u).ne e))

theorem depth_ne (s : Separated σ x y z) (r : Regular X Y) (sh : NoShort σ)
    (H : Hit σ X Y i j t) : edgeAt σ z y i h ≠ edgeAt σ z y j h := by
  intro e
  obtain ⟨v,_,p⟩ := s h (q.touches (active_closed H.first)) (q.touches (active_closed H.second))
    (q.project H.equal) e H.ne
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H.disjoint r sh (σ.apply_symm_apply _)
  exact H.symm.disjoint r sh (σ.apply_symm_apply _)

variable [Finite V]

theorem signs (s : Separated σ x y z) (r : Regular X Y) (sh : NoShort σ)
    (H : Hit σ X Y i j t) :
    depth σ x y z h i ≠ depth σ x y z h j ∧
    (edgeAt σ Z Y j t < edgeAt σ Z Y i t ↔ depth σ x y z h j < depth σ x y z h i) := by
  rcases lt_or_gt_of_ne (q.depth_ne s r sh H) with l|l
  · exact ⟨(depth_lt (x:=x) l).ne,iff_of_false (q.vertical _ _ l).not_gt (depth_lt l).not_gt⟩
  exact ⟨(depth_lt (x:=x) l).ne.symm,iff_of_true (q.vertical _ _ l) (depth_lt l)⟩

end Controls


section
variable {α : Type*} {l : Filter α} [Finite V] {x' y' z' : α → V → ℝ} {t' : α → ℝ}

theorem preserve_lt (f : α → ℝ) (g : α → ℝ)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    ∀ᶠ u in l, a < b → f u < g u := by
  by_cases e : a < b
  · exact (hf.eventually_lt hg e).mono (fun _ h _ => h)
  exact Eventually.of_forall (fun _ h => (e h).elim)

theorem eventually_controls (hy : Heights σ y)
    (hx' : Tendsto x' l (𝓝 x)) (hy' : Tendsto y' l (𝓝 y)) (hz' : Tendsto z' l (𝓝 z))
    (ht' : Tendsto t' l (𝓝 h)) :
    ∀ᶠ u in l, Controls σ x y z h (x' u) (y' u) (z' u) (t' u) := by
  have side {w' : α → V → ℝ} {w : V → ℝ} (hw : Tendsto w' l (𝓝 w)) :
      ∀ᶠ u in l, ∀ i j, edgeAt σ w y i h < edgeAt σ w y j h →
        edgeAt σ (w' u) (y' u) i (t' u) < edgeAt σ (w' u) (y' u) j (t' u) :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      preserve_lt _ _ (tends_xAt hw hy' (hy.edge i) ht') (tends_xAt hw hy' (hy.edge j) ht')))
  filter_upwards [eventually_all.mpr (fun i => preserve_lt _ _ (tends_coord hy' i) ht'),
    eventually_all.mpr (fun i => preserve_lt _ _ ht' (tends_coord hy' i)),
    side hx',side hz'] with u a b c d
  exact ⟨a,b,c,d⟩

end

end LeanK6.Divisibility.Slabs
end

