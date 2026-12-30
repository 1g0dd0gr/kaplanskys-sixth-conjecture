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

public import LeanK6.Moduli.UniversalCurve.Components.TreeRigidityAnchors
public import LeanK6.Moduli.UniversalCurve.Components.TreeFlags
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineRigid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry

open ProjectiveLine Components Geometry
open Data.Field
open Finset

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {hm : 2 ≤ m} {d d' : Data m K} {e : Geometry.curve hm d ≅ Geometry.curve hm d'}
variable (L : TreeIsomorphism (canonicalTree hm d) (canonicalTree hm d') e)

namespace TreeIsomorphism

include L

theorem vertex (V : Vtx d) : (L.v V).val = V.val :=
  tree_rigidity hm L.v L.edges L.marks V

theorem edge (N : Edge d) :
    ∃ M : Edge d', L.v N.val = M.val ∧ L.v (upper d N) = upper d' M :=
  tree_parent hm L.v (fun V W => (L.edges V W).mp) (L.marks none) N

theorem output (V : Vtx d) :
    Geometry.constant PLine.infinity ≫ (L.a V).hom = Geometry.constant PLine.infinity := by
  by_cases h : V.val = univ
  · have u : V = (reconstruct d).top hm := Subtype.ext h
    rw [u]
    exact L.marks_at none
  let N : Edge d := ⟨V,h⟩
  obtain ⟨M,l,k⟩ := L.edge N
  exact L.node_left N M l k

theorem marked_value (V : Vtx d) (i : Fin m) (h : i ∈ V.val) :
    Geometry.constant (PLine.affine (axisValue d V i)) ≫ (L.a V).hom =
      Geometry.constant (PLine.affine (axisValue d' (L.v V) i)) := by
  let T := reconstruct d
  have u := T.leaf_le hm (V:=V) h
  by_cases k : (T.leaf hm i).val = V.val
  · have r : T.leaf hm i = V := Subtype.ext k
    have s : L.v (T.leaf hm i) = (reconstruct d').leaf hm i := L.marks (some i)
    rw [← r,s]
    exact L.marks_at (some i)
  obtain ⟨N,g,w⟩ := bridge (C:=T) (U:=V) (T:=T.leaf hm i) (ssubset_of_subset_of_ne u k)
  obtain ⟨M,r,s⟩ := L.edge N
  have j := w (T.mem_leaf hm i)
  have j' : i ∈ M.val.val := by rw [← r,L.vertex]; exact j
  have x : upper d N = V := g
  rw [← x,s,Components.constant d N.val (upper d N) (ascend d N) j (first_mem _),
    Components.constant d' M.val (upper d' M) (ascend d' M) j' (first_mem _)]
  exact L.node_right N M r s

end TreeIsomorphism

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
