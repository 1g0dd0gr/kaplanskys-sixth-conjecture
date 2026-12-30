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
public import LeanK6.LinkInvariants.ClosedBraids.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Set Function
open scoped unitInterval

variable {g : Perm m} {b : Travel g} {e : Event m} {es : List (Event m)}

theorem plane_turn {u v : Turn × ℂ} (h : plane (tube u) = plane (tube v)) : u.1 = v.1 := by
  have hd : direction (around u) = direction (around v) := by
    apply Subtype.ext
    change plane (tube u) / (‖plane (tube u)‖ : ℂ) = plane (tube v) / (‖plane (tube v)‖ : ℂ)
    rw [h]
  rw [direction_around, direction_around] at hd
  exact AddCircle.injective_toCircle one_ne_zero hd

theorem plane_phase {s t : I} {i j : Fin m} (hs : s.val < 1) (ht : t.val < 1)
    (h : plane (strandPoint b s i) = plane (strandPoint b t j)) : s = t := by
  have e : (s.val : Turn) = (t.val : Turn) := plane_turn h
  obtain ⟨k, hk⟩ := turn_eq_iff.mp e
  apply Subtype.ext
  rw [← Int.fract_eq_self.mpr ⟨s.property.1, hs⟩, hk, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨t.property.1, ht⟩]

theorem strand_in_closed (b : Travel g) (t : I) (i : Fin m) :
    strandPoint b t i ∈ range (closed b) := (section_iff _ _ _).mpr (mem_range_self _)

theorem closed_strand {x : E3} (hx : x ∈ range (closed b)) :
    ∃ (t : I) (i : Fin m), t.val < 1 ∧ x = strandPoint b t i := by
  obtain ⟨⟨c, u⟩, rfl⟩ := hx
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [closed_coe]
  let s : ℝ := turns c * u
  refine ⟨phase s, (g ^ ⌊s⌋) c.out, Int.fract_lt_one _, ?_⟩
  have he := revolve_add b c.out (phase s).val ⌊s⌋
  rw [show (phase s).val + ⌊s⌋ = s from Int.fract_add_floor _, revolve_unit] at he
  exact he

theorem strand_injective (b : Travel g) (t : I) : Injective (strandPoint b t) :=
  fun _ _ h => (b t).property (Prod.mk.inj (tube_injective h)).2

def DoublePoint (b : Travel g) (x y : E3) : Prop :=
  x ∈ range (closed b) ∧ y ∈ range (closed b) ∧ x ≠ y ∧ plane x = plane y

def AtEvent (b : Travel g) (x y : E3) (e : Event m) : Prop :=
  (x = strandPoint b e.time e.left ∧ y = strandPoint b e.time e.right) ∨
    (x = strandPoint b e.time e.right ∧ y = strandPoint b e.time e.left)

theorem Crossing.double (h : Crossing b e) :
    DoublePoint b (strandPoint b e.time e.left) (strandPoint b e.time e.right) :=
  ⟨strand_in_closed _ _ _, strand_in_closed _ _ _,
    (strand_injective _ _).ne h.different, h.physical.1⟩

theorem Transcript.double_iff (h : Transcript b es) (x y : E3) :
    DoublePoint b x y ↔ ∃ e ∈ es, AtEvent b x y e := by
  constructor
  · rintro ⟨hx, hy, hn, he⟩
    obtain ⟨s, i, hs, rfl⟩ := closed_strand hx
    obtain ⟨t, j, ht, rfl⟩ := closed_strand hy
    obtain rfl := plane_phase hs ht he
    have hij : i ≠ j := fun h' => hn (congrArg _ h')
    have eq := (strandPoint_projection _ _ _ _).mp he
    obtain ⟨e, hem, rfl⟩ := h.complete _ _ _ hij eq
    refine ⟨e, hem, ?_⟩
    rcases (h.checked _ hem).unique _ _ hij eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro ⟨e, hem, he⟩
    have hd := (h.checked _ hem).double
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · exact ⟨hd.2.1, hd.1, hd.2.2.1.symm, hd.2.2.2.symm⟩

theorem AtEvent.left_slot {x y : E3} (h : AtEvent b x y e) :
    ∃ i, x = strandPoint b e.time i := by
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact ⟨_, hx⟩

theorem Transcript.unique_double (h : Transcript b es) {x y : E3} (hx : DoublePoint b x y) :
    ∃! e, e ∈ es ∧ AtEvent b x y e := by
  obtain ⟨e, he, ha⟩ := (h.double_iff x y).mp hx
  refine ⟨e, ⟨he, ha⟩, ?_⟩
  rintro f ⟨hf, hb⟩
  obtain ⟨i, hi⟩ := ha.left_slot
  obtain ⟨j, hj⟩ := hb.left_slot
  have h₁ := h.checked _ hf
  have h₂ := h.checked _ he
  exact h₁.determined h₂ (plane_phase h₁.inside.2 h₂.inside.2
    (congrArg plane (hj.symm.trans hi)))

theorem Transcript.no_triple (h : Transcript b es) {x y z : E3}
    (hxy : DoublePoint b x y) (hxz : DoublePoint b x z) : y = z := by
  obtain ⟨e, he, ha⟩ := (h.double_iff x y).mp hxy
  obtain ⟨f, hf, hb⟩ := (h.double_iff x z).mp hxz
  obtain ⟨i, hi⟩ := ha.left_slot
  obtain ⟨j, hj⟩ := hb.left_slot
  have h₁ := h.checked _ hf
  have h₂ := h.checked _ he
  obtain rfl := h₁.determined h₂ (plane_phase h₁.inside.2 h₂.inside.2
    (congrArg plane (hj.symm.trans hi)))
  have hn := h₁.double.2.2.1
  rcases ha with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hb with ⟨hx', hz⟩ | ⟨hx', hz⟩
  · exact hy.trans hz.symm
  · exact (hn (hx.symm.trans hx')).elim
  · exact (hn (hx'.symm.trans hx)).elim
  · exact hy.trans hz.symm

end LeanK6.Divisibility.SpatialBraid
end

