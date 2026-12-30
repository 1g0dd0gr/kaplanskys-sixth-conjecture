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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionSeparate
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionCalibration
public import LeanK6.Moduli.UniversalCurve.Components.TreeAlignment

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


open Models Geometry ProjectiveLine Universal
open Finset
variable {A : SchemeOver} {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

namespace Models.RationalTree

variable (G : RationalTree hm p s) (hs : Function.Injective s)
  (hi : ∀ i, ∃ a, G.marks (some i) = PLine.affine a)

open Contraction

def positions : Positions G.tree K where
  z U i := if e : U ∈ G.tree.vertices then G.label hi ⟨U,e⟩ i else 0
  different {U i j} f := by
    rw [dite_eq_left f.vertex,dite_eq_left f.vertex]
    exact G.label_ne hs hi (V:=⟨U,f.vertex⟩) f
  collapse {U V} hu hv l i j a b := by
    rw [dite_eq_left hv,dite_eq_left hv]
    exact G.label_eq hi (V:=⟨V,hv⟩) (W:=⟨U,hu⟩) l a b

theorem at_vertex (V : G.tree.Vertex) (i : Fin m) :
    (G.positions hs hi).z V.val i = G.label hi V i := by
  simp only [positions,dite_eq_left V.property]

def alignment : Alignment G (G.positions hs hi).data where
  vertex := (G.positions hs hi).vertex
  edge := (G.positions hs hi).edge
  lower _ := rfl
  upper N := (G.positions hs hi).upper N
  platform i := (G.positions hs hi).platform hm i
  a := (G.positions hs hi).a
  b := (G.positions hs hi).b
  ne V := (G.positions hs hi).distinct V
  attachment N := by
    rw [← (G.positions hs hi).at_attachment N,G.at_vertex hs hi,G.at_child hi N (first_mem _)]
  marks i := by
    let V := G.tree.leaf hm i
    have e := (G.positions hs hi).calibrated (V:=V) (G.tree.mem_leaf hm i)
    rw [G.at_vertex hs hi] at e
    exact (G.at_leaf hi i).trans (congrArg PLine.affine e)

include hs hi in
theorem exists_alignment : ∃ d : Data m K, Nonempty (Alignment G d) :=
  ⟨(G.positions hs hi).data,⟨G.alignment hs hi⟩⟩

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
