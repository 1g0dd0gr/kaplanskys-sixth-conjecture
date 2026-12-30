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

public import LeanK6.Moduli.MarkedSpheres.Slots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C : Tree m} {U : C.Vertex} {V : C.Node} {i j : Fin m}

def expand (p : C.Data) (U : C.Vertex) (i : Fin m) : ℂ :=
  spot p.1 U i + if h : ∃ V, Descendant U i V then p.2 h.choose * expand p h.choose.val i else 0
termination_by U.val.card
decreasing_by
  have e := h.choose_spec.1
  have up := C.parent_above h.choose
  rw [e] at up
  exact card_lt_card up

variable (p : C.Data)

theorem expand_child (h : Descendant U i V) :
    expand p U i = spot p.1 U i + p.2 V * expand p V.val i := by
  have d : ∃ S, Descendant U i S := ⟨V,h⟩
  have eq := branch_unique (d.choose_spec.1.trans h.1.symm) d.choose_spec.2 h.2
  rw [expand,dite_eq_left d,eq]

theorem expand_parent (h : i ∈ V.val.val) :
    expand p (C.parent V) i =
      spot p.1 (C.parent V) (first V.val) + p.2 V * expand p V.val i := by
  rw [expand_child p (V:=V) ⟨rfl,h⟩,spot_same p.1 ((C.parent_above V).1 h)
    (canonical_base V).1 (C.constant V.val.property (C.parent V).property
      (C.parent_above V) h (first_mem _))]

theorem expand_first (U : C.Vertex) : expand p U (first U) = 0 := by
  by_cases h : ∃ V, Descendant U (first U) V
  · obtain ⟨V,d⟩ := h
    have lt : V.val.val ⊂ U.val := d.1 ▸ C.parent_above V
    have eq : first U = first V.val :=
      le_antisymm (first_le (lt.1 (first_mem _))) (first_le d.2)
    rw [expand_child p d,spot_first,eq,expand_first V.val,mul_zero,add_zero]
  rw [expand,dite_eq_right h,spot_first,add_zero]
termination_by U.val.card
decreasing_by exact card_lt_card lt

theorem expand_canonical (h : Canonical U i) : expand p U i = spot p.1 U i := by
  by_cases g : ∃ V, Descendant U i V
  · obtain ⟨V,d⟩ := g
    have e := d.1
    subst U
    have eq := h.rep.symm.trans (rep_parent d.2)
    rw [expand_child p d,eq,expand_first,mul_zero,add_zero]
  rw [expand,dite_eq_right g,add_zero]

theorem expand_second (U : C.Vertex) : expand p U (second U) = 1 := by
  rw [expand_canonical p (canonical_second U),spot_second]

theorem expand_slot (s : C.Free) : expand p s.1 s.2.val = p.1 s := by
  rw [expand_canonical p s.2.property.1,spot_slot]

theorem expand_zero (f : C.Shape) (U : C.Vertex) (i : Fin m) :
    expand (f,0) U i = spot f U i := by
  rw [expand]
  split <;> simp

theorem expand_difference (V : C.Node) : expand p (C.parent V) (second V.val) -
    expand p (C.parent V) (first V.val) = p.2 V := by
  rw [expand_parent p (canonical_second V.val).1,expand_parent p (first_mem V.val),
    expand_first,expand_second,mul_one,mul_zero,add_zero,add_sub_cancel_left]

end Tree

end LeanK6.Divisibility.Moduli
end
