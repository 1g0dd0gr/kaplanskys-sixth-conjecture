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

public import LeanK6.Moduli.MarkedSpheres.Affine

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
variable {C : Tree m} (p : C.Data) {i j : Fin m}

def retains : Finset (Cluster m) :=
  C.vertices.filter fun S => ∀ V : C.Node, V.val.val = S → p.2 V = 0

theorem retains_subset : retains p ⊆ C.vertices := filter_subset _ _

theorem retains_node (V : C.Node) : V.val.val ∈ retains p ↔ p.2 V = 0 := by
  rw [retains,mem_filter]
  exact ⟨fun h => h.2 V rfl,fun h => ⟨V.val.property,fun W e =>
    (show W = V from Subtype.ext (Subtype.ext e)).symm ▸ h⟩⟩

theorem rise (V : C.Vertex) (hi : i ∈ V.val) (hj : j ∈ V.val)
    (ne : expand p V i ≠ expand p V j) :
    ∃ U : C.Vertex, U.val ∈ retains p ∧ V.val ⊆ U.val ∧ expand p U i ≠ expand p U j := by
  by_cases h : V.val ∈ retains p
  · exact ⟨V,h,Subset.refl _,ne⟩
  have v : V.val ≠ univ := by
    intro e
    exact h (mem_filter.mpr ⟨V.property,fun W he => False.elim (W.property (he.trans e))⟩)
  let S : C.Node := ⟨V,v⟩
  have active : p.2 S ≠ 0 := ((retains_node p S).not).mp h
  have lt : V.val ⊂ (C.parent S).val := C.parent_above S
  have up : expand p (C.parent S) i ≠ expand p (C.parent S) j := by
    rw [expand_parent p (V:=S) hi,expand_parent p (V:=S) hj]
    exact fun e => ne (mul_left_cancel₀ active (add_left_cancel e))
  obtain ⟨U,hu,le,d⟩ := rise (C.parent S) (lt.1 hi) (lt.1 hj) up
  exact ⟨U,hu,Subset.trans lt.1 le,d⟩
termination_by m - V.val.card
decreasing_by
  have d := card_lt_card lt
  have e := card_le_univ (C.parent S).val
  rw [Fintype.card_fin] at e
  change m - (C.parent S).val.card < m - V.val.card
  omega

theorem collapsed {V U : C.Vertex} (v : V.val ∈ retains p) (lt : V.val ⊂ U.val)
    (hi : i ∈ V.val) (hj : j ∈ V.val) : expand p U i = expand p U j := by
  let S : C.Node := ⟨V,fun e => lt.2 (by change V.val = _ at e;rw [e];exact subset_univ _)⟩
  have z := (retains_node p S).mp v
  have sub := C.parent_le S (T:=U) lt
  obtain ⟨a,b,e⟩ := expand_ratio p _ _ sub
  have up : V.val ⊆ (C.parent S).val := (C.parent_above S).1
  rw [e i (up hi),e j (up hj),expand_parent p (V:=S) hi,expand_parent p (V:=S) hj,z,
    zero_mul,zero_mul]

def positions (S : Cluster m) (i : Fin m) :=
  if h : S ∈ C.vertices then expand p ⟨S,h⟩ i else 0

theorem position (U : C.Vertex) (i : Fin m) : positions p U.val i = expand p U i := by
  rw [positions,dite_eq_left U.property]

end Tree

end LeanK6.Divisibility.Moduli
end
