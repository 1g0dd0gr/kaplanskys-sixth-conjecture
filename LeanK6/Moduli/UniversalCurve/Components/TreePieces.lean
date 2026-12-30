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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ClosedAssembly
public import LeanK6.Moduli.UniversalCurve.StableFamilies.RationalTree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

open ProjectiveLine Components
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable (G : RationalTree hm p s)

namespace RationalTree

open Geometry

abbrev piece (V : G.tree.Vertex) := (G.branch V).left

theorem neighbors {x : A.left} {V W : G.tree.Vertex} (h : x ∈ Set.range (G.piece V))
    (k : x ∈ Set.range (G.piece W)) (n : V ≠ W) : touching G.tree V W := by
  by_contra r
  exact Set.disjoint_left.mp (G.separate V W n r) h k

theorem pair (x : A.left) : ∃ V W, ∀ U, x ∈ Set.range (G.piece U) → U = V ∨ U = W := by
  let E : Finset G.tree.Vertex := univ.filter (fun V => x ∈ Set.range (G.piece V))
  obtain ⟨L,r⟩ := G.cover x
  have ne : E.Nonempty := ⟨L,mem_filter.mpr ⟨mem_univ _,r⟩⟩
  obtain ⟨V,u,h⟩ := exists_min_image E (fun V => V.val.card) ne
  have up (U : G.tree.Vertex) (a : x ∈ Set.range (G.piece U)) (b : U ≠ V) :
      ∃ N : G.tree.Node, V = N.val ∧ U = G.tree.parent N := by
    rcases G.neighbors (mem_filter.mp u).2 a b.symm with s|⟨N,l,t⟩
    · exact s
    have e := h U (mem_filter.mpr ⟨mem_univ _,a⟩)
    rw [l,t] at e
    exact (not_le.mpr (card_lt_card (G.tree.parent_above N)) e).elim
  by_cases k : V.val = univ
  · refine ⟨V,V,fun U a => .inl ?_⟩
    by_contra b
    obtain ⟨N,l,_⟩ := up U a b
    exact N.property (l ▸ k)
  let N : G.tree.Node := ⟨V,k⟩
  refine ⟨V,G.tree.parent N,?_⟩
  intro U a
  by_cases b : U = V
  · exact .inl b
  obtain ⟨M,l,t⟩ := up U a b
  exact .inr (t.trans (congrArg G.tree.parent (show M = N from Subtype.ext l.symm)))

theorem pieces : ClosedCover.Pieces G.piece :=
  ⟨G.closed,G.cover,G.pair⟩

theorem ext {f g : A ⟶ B} (h : ∀ V, G.branch V ≫ f = G.branch V ≫ g) : f = g := by
  have := G.reduced
  exact over_ext (G.pieces.ext fun V => congrArg (fun a : line (spec K) ⟶ B => a.left) (h V))

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
