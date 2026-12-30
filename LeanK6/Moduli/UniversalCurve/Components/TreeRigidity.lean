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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RationalTree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models

open Finset

variable {m : ℕ} {T U : Tree m}
variable (hm : 2 ≤ m) (e : T.Vertex ≃ U.Vertex)
variable (edges : ∀ V W, touching T V W → touching U (e V) (e W))
variable (root : e (T.top hm) = U.top hm)

include edges root in
theorem tree_parent (N : T.Node) :
    ∃ M : U.Node, e N.val = M.val ∧ e (T.parent N) = U.parent M := by
  rcases edges N.val (T.parent N) (Or.inl ⟨N,rfl,rfl⟩) with forward|⟨M,h,k⟩
  · exact forward
  exfalso
  have not_top : (T.parent N).val ≠ univ := by
    intro htop
    have t : T.parent N = T.top hm := Subtype.ext htop
    exact M.property (congrArg Subtype.val (h.symm.trans ((congrArg e t).trans root)))
  let P : T.Node := ⟨T.parent N,not_top⟩
  have smaller := card_lt_card (T.parent_above N)
  obtain ⟨L,r,s⟩ := tree_parent P
  have eq : M = L := Subtype.ext (h.symm.trans r)
  have bad : N.val = T.parent P := e.injective (k.trans ((congrArg U.parent eq).trans s.symm))
  exact (T.parent_above N).2 (fun i hi => bad.symm ▸ (T.parent_above P).1 hi)
termination_by m - N.val.val.card
decreasing_by
  have hcard : (T.parent N).val.card ≤ m := by simpa using card_le_univ (T.parent N).val
  change m - (T.parent N).val.card < m - N.val.val.card
  omega

include edges root in
theorem tree_mono (V W : T.Vertex) (h : V.val ⊆ W.val) :
    (e V).val ⊆ (e W).val := by
  by_cases eq : V = W
  · rw [eq]
  have lt : V.val ⊂ W.val := ssubset_of_subset_of_ne h (fun a => eq (Subtype.ext a))
  have nt : V.val ≠ univ := fun a => lt.2 (a.symm ▸ subset_univ W.val)
  let N : T.Node := ⟨V,nt⟩
  obtain ⟨M,r,s⟩ := tree_parent hm e edges root N
  have inc : (e V).val ⊆ (e (T.parent N)).val := by
    change (e N.val).val ⊆ _
    rw [r,s]
    exact (U.parent_above M).1
  exact inc.trans (tree_mono (T.parent N) W (T.parent_le N lt))
termination_by m - V.val.card
decreasing_by
  have hcard : (T.parent N).val.card ≤ m := by simpa using card_le_univ (T.parent N).val
  have smaller : V.val.card < (T.parent N).val.card := card_lt_card (T.parent_above N)
  change m - (T.parent N).val.card < m - V.val.card
  omega

theorem tree_rigidity (hm : 2 ≤ m) (e : T.Vertex ≃ U.Vertex)
    (edges : ∀ V W, touching T V W ↔ touching U (e V) (e W))
    (marks : ∀ i, e (T.platform hm i) = U.platform hm i) (V : T.Vertex) :
    (e V).val = V.val := by
  have back : ∀ A B, touching U A B → touching T (e.symm A) (e.symm B) := by
    intro A B ab
    apply (edges _ _).mpr
    simpa using ab
  have inv : ∀ i, e.symm (U.platform hm i) = T.platform hm i :=
    fun i => e.symm_apply_eq.mpr (marks i).symm
  ext i
  rw [← T.leaf_iff hm i V,← U.leaf_iff hm i (e V)]
  have le : e (T.leaf hm i) = U.leaf hm i := marks (some i)
  constructor
  · intro h
    rw [← le] at h
    simpa using tree_mono hm e.symm back (inv none) _ _ h
  intro h
  rw [← le]
  exact tree_mono hm e (fun A B => (edges A B).mp) (marks none) _ _ h

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
