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

public import LeanK6.Moduli.RootStacks.Equations.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open CategoryTheory

abbrev TreeIndex (m : ℕ) := ↥(Set.range (fun T : Tree m => T.join))

def index (T : Tree m) : TreeIndex m := ⟨T.join,T,rfl⟩

def tree (i : TreeIndex m) : Tree m := i.property.choose

theorem tree_join (i : TreeIndex m) : (tree i).join = i.val := i.property.choose_spec

theorem tree_locus (T : Tree m) : (tree (index T)).locus = T.locus := by
  unfold locus
  rw [tree_join]; rfl

theorem tree_finite (m : ℕ) : Finite (TreeIndex m) := inferInstance

theorem tree_cover (q : Curves m) : ∃ i : TreeIndex m, q ∈ (tree i).locus := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  refine ⟨index (reconstruct x),?_⟩
  rw [tree_locus,Tree.mem_locus]
  exact RootCurve.around x

abbrev FiniteNormal (m r : ℕ) := Σ i : TreeIndex m, (chart (tree i) r).C

def finiteBase (m r : ℕ) [NeZero r] : C(FiniteNormal m r, RootCurve m r) :=
  ⟨fun x => interpret (tree x.1) r x.2,continuous_sigma fun i => (interpret (tree i) r).continuous⟩

theorem finite_sections [Fact (2 ≤ m)] [NeZero r] (x : RootCurve m r) :
    ∃ V : Set (RootCurve m r), IsOpen V ∧ x ∈ V ∧ ∃ s : C(V, FiniteNormal m r),
    ∃ a : ∀ y : V, finiteBase m r (s y) ⟶ y.val, ∀ k, Continuous fun y => (a y).scale k := by
  obtain ⟨i,h⟩ := tree_cover x.base
  obtain ⟨V,o,hx,s,a,c⟩ := chart_sections x h
  exact ⟨V,o,hx,⟨fun y => ⟨i,s y⟩,continuous_sigmaMk.comp s.continuous⟩,a,c⟩

end LeanK6.Divisibility.RootAlgebra
end
