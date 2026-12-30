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
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


open Models Geometry ProjectiveLine Universal
open Finset
variable {A : SchemeOver} {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

namespace Models.RationalTree

variable (G : RationalTree hm p s) (hs : Function.Injective s)
  (hi : ∀ i, ∃ a, G.marks (some i) = PLine.affine a)

def label (V : G.tree.Vertex) (i : Fin m) : K :=
  if h : ∃ N : G.tree.Node, Descendant V i N then
    G.attachment h.choose
  else (hi i).choose

theorem at_child (N : G.tree.Node) {i : Fin m} (h : i ∈ N.val.val) :
    G.label hi (G.tree.parent N) i = G.attachment N := by
  have e : ∃ M, Descendant (G.tree.parent N) i M := ⟨N,rfl,h⟩
  rw [label,dite_eq_left e,branch_unique e.choose_spec.1 e.choose_spec.2 h]

theorem at_leaf (i : Fin m) : G.marks (some i) = PLine.affine (G.label hi (G.tree.leaf hm i) i) := by
  have e : ¬ ∃ M, Descendant (G.tree.leaf hm i) i M := by
    rintro ⟨M,k,g⟩
    apply (G.tree.parent_above M).2
    rw [k]
    exact G.tree.leaf_le hm g
  rw [label,dite_eq_right e]
  exact (hi i).choose_spec

theorem incidence_flag (N : G.tree.Node) :
    Geometry.constant PLine.infinity ≫ G.branch N.val =
      Geometry.constant (PLine.affine (G.attachment N)) ≫ G.branch (G.tree.parent N) :=
  Models.over_ext (G.meet N).w

theorem label_cases (V : G.tree.Vertex) {i : Fin m} (e : i ∈ V.val) :
    (Geometry.constant (PLine.affine (G.label hi V i)) ≫ G.branch V = s (some i)) ∨
    ∃ N : G.tree.Node, Descendant V i N ∧
      Geometry.constant (PLine.affine (G.label hi V i)) ≫ G.branch V =
        Geometry.constant PLine.infinity ≫ G.branch N.val := by
  by_cases h : G.tree.leaf hm i = V
  · subst V
    exact .inl ((G.marked _ _ _).mpr ⟨rfl,(G.at_leaf hi i).symm⟩).symm
  have l := ssubset_of_subset_of_ne (G.tree.leaf_le hm (V:=V) e)
    (fun k => h (Subtype.ext k))
  obtain ⟨N,rfl,z⟩ := bridge (T:=G.tree.leaf hm i) (U:=V) l
  have f := z (G.tree.mem_leaf hm i)
  exact .inr ⟨N,⟨rfl,f⟩,by rw [G.at_child hi N f,G.incidence_flag N]⟩

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
