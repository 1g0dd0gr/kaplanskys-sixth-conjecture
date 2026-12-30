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

public import LeanK6.Moduli.MarkedSpheres.Plumbing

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
variable {C : Tree m} (hm : 2 ≤ m)

abbrev Outgoing (C : Tree m) := Σ U : C.Vertex, {i // Canonical U i}

theorem canonical_mark (C : Tree m) (i : Fin m) : Canonical (C.leaf hm i) i := by
  refine ⟨C.mem_leaf hm i,fun j hj e => ?_⟩
  by_cases ne : i = j
  · exact ne.le
  have f := C.fork ne
  have le := f.le (C.leaf hm i).property (C.mem_leaf hm i) hj
  have eq := Subset.antisymm le (C.leaf_le hm (V:=⟨_,f.vertex⟩) f.left)
  exact False.elim (f.split (by rw [eq];exact e.symm))

def mark (C : Tree m) (i : Fin m) : C.Outgoing := ⟨_,i,C.canonical_mark hm i⟩

def edge (S : C.Node) : C.Outgoing := ⟨_,_,canonical_base S⟩

theorem outgoing_edge {U : C.Vertex} {i : Fin m} (h : Canonical U i) (V : C.Node)
    (e : C.parent V = U) (hi : i ∈ V.val.val) :
    edge V = (⟨U,i,h⟩ : C.Outgoing) := by
  subst U
  have t := (rep_parent hi).symm.trans h.rep
  subst i
  rfl

theorem outgoing_onto (C : Tree m) :
    Function.Surjective (Sum.elim (C.mark hm) (@edge m C)) := by
  rintro ⟨U,i,h⟩
  by_cases e : C.leaf hm i = U
  · subst U
    exact ⟨.inl i,rfl⟩
  have lt := ssubset_of_subset_of_ne (C.leaf_le hm h.1) (fun a => e (Subtype.ext a))
  obtain ⟨V,v,s⟩ := bridge (T:=C.leaf hm i) (U:=U) lt
  exact ⟨.inr V,outgoing_edge h V v (s (C.mem_leaf hm i))⟩

def label {C : Tree m} (v : C.Outgoing) : Fin m := v.2.val

theorem mark_ne_edge (C : Tree m) (i : Fin m) (V : C.Node) : C.mark hm i ≠ edge V := by
  intro e
  have g : i = first V.val := congrArg label e
  have h : C.leaf hm i = C.parent V := congrArg Sigma.fst e
  apply (C.parent_above V).2
  rw [← h]
  exact C.leaf_le hm (V:=V.val) (g.symm ▸ first_mem _)

theorem outgoing_injective (C : Tree m) :
    Function.Injective (Sum.elim (C.mark hm) (@edge m C)) := by
  rintro (i|S) (j|T) e
  · exact congrArg Sum.inl (congrArg label e)
  · exact False.elim (C.mark_ne_edge hm i T e)
  · exact False.elim (C.mark_ne_edge hm j S e.symm)
  have a : C.parent S = C.parent T := congrArg Sigma.fst e
  have b : first S.val = first T.val := congrArg label e
  exact congrArg Sum.inr (branch_unique a (first_mem _) (b.symm ▸ first_mem _))

include hm in
theorem outgoing_card (C : Tree m) : Fintype.card C.Outgoing = m + Fintype.card C.Node := by
  have e := Equiv.ofBijective _ ⟨C.outgoing_injective hm,C.outgoing_onto hm⟩
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin]

end Tree

end LeanK6.Divisibility.Moduli
end
