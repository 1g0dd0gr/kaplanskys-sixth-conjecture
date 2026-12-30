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

public import LeanK6.Moduli.MarkedSpheres.Recovery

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
variable {C : Tree m} {U : C.Vertex} {V : C.Node} {i j k : Fin m}
variable {q : Curves m}

theorem recovered_spot (q : Curves m) (h : Canonical U i) :
    spot (C.recover q).1 U i = readPos q U i := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  by_cases eq : i = first U
  · rw [eq,spot_first,readPos_forget,(screen_zero _ _ _).2]
  by_cases ne : i = second U
  · rw [ne,spot_second,readPos_forget,(screen_one _ (anchors U).ne).2]
  exact spot_slot _ ⟨U,i,h,eq,ne⟩

theorem recovered_child (h : q ∈ C.locus) (hi : i ∈ V.val.val) :
    readPos q (C.parent V) i = readPos q (C.parent V) (first V.val) +
      (C.recover q).2 V * readPos q V.val i := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [mem_locus] at h
  have a := lifted_subset h (anchors (C.parent V))
  have b := lifted_subset h (anchors V.val)
  have le := (C.parent_above V).1
  simp only [recover,readPos_forget]
  exact (compose x (anchors (C.parent V)).ne (anchors V.val).ne
    (a (le (first_mem _))) (a (le (canonical_second V.val).1)) (b hi)).2

theorem recovered_expand (h : q ∈ C.locus) (U : C.Vertex) (hi : i ∈ U.val) :
    expand (C.recover q) U i = readPos q U i := by
  by_cases d : ∃ V, Descendant U i V
  · obtain ⟨V,e,hV⟩ := d
    have lt : V.val.val ⊂ U.val := e ▸ C.parent_above V
    have subeq := recovered_expand h V.val hV
    subst U
    rw [expand_parent _ hV,recovered_spot _ (canonical_base V),subeq]
    exact (recovered_child h hV).symm
  have can : Canonical U i := branch_single hi d ▸ canonical_rep hi
  rw [expand_canonical _ can,recovered_spot _ can]
termination_by U.val.card
decreasing_by exact card_lt_card lt

theorem recover_mem (h : q ∈ C.locus) : C.recover q ∈ C.region := by
  intro U i j f
  rw [recovered_expand h U f.left,recovered_expand h U f.right]
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [mem_locus] at h
  rw [readPos_forget]
  exact separate x (anchors U).ne f.ne (domain_same h f (anchors U))

theorem recovered_coord (h : q ∈ C.locus) (f : C.Fork U.val i j) (hk : k ∈ U.val) :
    (smooth (recover_mem h)).coord i k j = q.coords i k j := by
  rw [smooth_chart _ f hk,normalize,recovered_expand h U f.left,recovered_expand h U f.right,
    recovered_expand h U hk]
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  rw [mem_locus] at h
  rw [readPos_forget,coords_forget]
  have s := lifted_subset h (anchors U)
  have e := rebase x (anchors U).ne (s f.left) (s f.right)
    (separate x (anchors U).ne f.ne (domain_same h f (anchors U))) (s hk)
  exact (congrArg (fun z : ℂ => (z : OnePoint ℂ)) e.2.symm).trans (coe_value (mem_support.mp e.1))

end Tree

end LeanK6.Divisibility.Moduli
end
