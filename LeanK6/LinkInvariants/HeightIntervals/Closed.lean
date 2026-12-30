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

public import LeanK6.LinkInvariants.HeightIntervals.Near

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

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

theorem bounded_critical (l : ∀ i, a < Y i) (r : ∀ i, Y i < b) (p : Critical σ X Y t) :
    a < t ∧ t < b := by
  rcases p with ⟨v,rfl⟩|⟨i,j,u⟩
  · exact ⟨l _,r _⟩
  exact ⟨u.first.below.elim (fun e => (l _).trans e) (fun e => (l _).trans e),
    u.first.above.elim (fun e => e.trans (r _)) (fun e => e.trans (r _))⟩

theorem outer_cuts (l : ∀ i, a < y i) (r : ∀ i, y i < b)
    (ca : Controls σ x y z a X Y Z a) (cb : Controls σ x y z b X Y Z b)
    (T : Trace σ X Y Z es) :
    SectionAt σ x y z a X Y Z a [] ∧ SectionAt σ x y z b X Y Z b [] ∧ portion a b es = es := by
  have q : ∀ {u}, Critical σ X Y u → a < u ∧ u < b := fun h =>
    bounded_critical (fun i => ca.bottom _ (l i)) (fun i => cb.top _ (r i)) h
  refine ⟨⟨fun i => (l i).ne.symm,fun h => lt_irrefl _ (q h).1,
    ca,slice_of_no_below fun u lt h => lt.not_gt (q h).1⟩,
    ⟨fun i => (r i).ne,fun h => lt_irrefl _ (q h).2,cb,
    slice_of_no_above fun u lt h => lt.not_gt (q h).2⟩,
    portion_all (fun e he => q ((T.sound e he).critical))⟩

variable [Finite V] {X' Y' Z' : V → ℝ}

theorem close (l : ∀ i, a < y i) (r : ∀ i, y i < b)
    (ca : Controls σ x y z a X Y Z a) (cb : Controls σ x y z b X Y Z b)
    (ca' : Controls σ x y z a X' Y' Z' a) (cb' : Controls σ x y z b X' Y' Z' b)
    (o : up σ Y = up σ y) (o' : up σ Y' = up σ y)
    (T : Trace σ X Y Z es) (T' : Trace σ X' Y' Z' fs)
    {p q} (P : Picture σ Y color K es [] [] p) (Q : Picture σ Y' color L fs [] [] q)
    (H : Reach σ x y z X Y Z X' Y' Z' color K L A es fs a b) :
    Isotopic p q := by
  obtain ⟨U,hU,W,hW,H⟩ := H
  obtain ⟨la,lb,e⟩ := outer_cuts l r ca cb T
  obtain ⟨la',lb',e'⟩ := outer_cuts l r ca' cb' T'
  apply close_square (σ:=σ) (color:=color) (y:=y) (A:=A)
    (R:=elevation σ y z a) (R':=elevation σ y z b) _ (.wires _) (.wires _)
  apply H a (mem_of_mem_nhds hU) b (mem_of_mem_nhds hW) la lb la' lb' _ _ (.wires _) (.wires _)
  · rw [e]
    exact P.reorient_closed o
  · rw [e']
    exact Q.reorient_closed o'

theorem enclose (y : V → ℝ) : ∃ a b : ℝ, a < b ∧ (∀ i, a < y i) ∧ ∀ i, y i < b := by
  obtain ⟨u,hu⟩ := (finite_range y).bddBelow
  obtain ⟨v,hv⟩ := (finite_range y).bddAbove
  obtain ⟨a,ha⟩ := exists_lt u
  obtain ⟨b,hb⟩ := exists_gt (max a v)
  exact ⟨a,b,(le_max_left ..).trans_lt hb,fun i => ha.trans_le (hu ⟨i,rfl⟩),
    fun i => (hv ⟨i,rfl⟩).trans_lt ((le_max_right ..).trans_lt hb)⟩

variable {I : Type*} {l₀ : Filter I} {F G J F' G' J' : I → V → ℝ}

theorem eventually_oriented (hy : Heights σ y) (g : Tendsto G l₀ (𝓝 y)) :
    ∀ᶠ w in l₀, up σ (G w) = up σ y := by
  have h (i : V) : ∀ᶠ w in l₀, up σ (G w) i = up σ y i := by
    rcases lt_or_gt_of_ne (hy.edge i) with lt|lt
    · filter_upwards [(tends_coord g _).eventually_lt (tends_coord g _) lt] with w u
      simp [LinkPosition.up,u,lt]
    filter_upwards [(tends_coord g _).eventually_lt (tends_coord g _) lt] with w u
    simp [LinkPosition.up,u.not_gt,lt.not_gt]
  exact (eventually_all.mpr h).mono fun _ e => funext e


theorem eventually_isotopic (ctr : Centered σ x y z)
    (f : Tendsto F l₀ (𝓝 x)) (g : Tendsto G l₀ (𝓝 y)) (j : Tendsto J l₀ (𝓝 z))
    (f' : Tendsto F' l₀ (𝓝 x)) (g' : Tendsto G' l₀ (𝓝 y)) (j' : Tendsto J' l₀ (𝓝 z))
    (hc : ∀ i, color (σ i) = color i) :
    ∀ᶠ w in l₀, ∀ (r : Regular (F w) (G w)) (r' : Regular (F' w) (G' w)) (K L : V → ℤ),
      (∃ A, ∀ v, Balance σ y K L A (shift σ y z (F w) (G w) (F' w) (G' w)) v) →
      Isotopic (correctedDiagram r ctr.short (J w) hc K)
        (correctedDiagram r' ctr.short (J' w) hc L) := by
  obtain ⟨a,b,ab,l,u⟩ := enclose y
  have ra := connect ctr f g j f' g' j' color ab (fun i => (l i).ne.symm) (fun i => (u i).ne)
  filter_upwards [ra,eventually_oriented ctr.height g,eventually_oriented ctr.height g',
    eventually_controls ctr.height f g j (h:=a) tendsto_const_nhds,
    eventually_controls ctr.height f g j (h:=b) tendsto_const_nhds,
    eventually_controls ctr.height f' g' j' (h:=a) tendsto_const_nhds,
    eventually_controls ctr.height f' g' j' (h:=b) tendsto_const_nhds]
    with w h o o' ca cb ca' cb' r r' K L bal
  obtain ⟨A,hA⟩ := bal
  obtain ⟨es,T,P⟩ := corrected_draws r ctr.short (J w) hc K
  obtain ⟨fs,T',Q⟩ := corrected_draws r' ctr.short (J' w) hc L
  exact close l u ca cb ca' cb' o o' T T' (.twisted P) (.twisted Q) (h r r' o o' T T' hA)

end LeanK6.Divisibility.Slabs
end

