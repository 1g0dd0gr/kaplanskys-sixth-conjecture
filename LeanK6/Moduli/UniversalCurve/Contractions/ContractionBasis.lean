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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionFinite
public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionOutput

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

variable (G : RationalTree hm p s)
open Contraction

def special (V : G.tree.Vertex) (M : Contraction.Change K) (z : PLine K) : Prop :=
  ∃ w : PLine K, flagged (T:=G.tree) G.branch s V w ∧ FractionalLinear.act M w = z

structure NormalizedFrames where
  change : G.tree.Vertex → Contraction.Change K
  fixed : ∀ N : G.tree.Node, FractionalLinear.act (change N.val) PLine.infinity = PLine.infinity
  root : FractionalLinear.act (change (G.tree.top hm)) (G.marks none) = PLine.infinity
  triple : ∀ V, G.special V (change V) (PLine.affine 0) ∧
    G.special V (change V) (PLine.affine 1) ∧ G.special V (change V) PLine.infinity

theorem basis_exists : Nonempty G.NormalizedFrames := by
  obtain ⟨M,h,h₀,h₁⟩ := Change.normalize_output (G.marks none)
  let f : G.tree.Vertex → Contraction.Change K :=
    fun V => if V = G.tree.top hm then M else Change.identity K
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro N
    have k : N.val ≠ G.tree.top hm := fun e => N.property (congrArg Subtype.val e)
    simp only [f,ite_eq_right k,Change.act_identity]
  · simpa only [f,ite_eq_left rfl] using h
  intro V
  obtain ⟨a,b,c⟩ := G.stable V
  by_cases k : V = G.tree.top hm
  · subst V
    simp only [f,ite_eq_left rfl]
    refine ⟨?_,?_,G.marks none,
      .inl ⟨none,(G.marked _ _ _).mpr ⟨rfl,rfl⟩⟩,h⟩
    · rcases h₀ with e|e
      · exact ⟨_,a,e⟩
      exact ⟨_,c,e⟩
    · rcases h₁ with e|e
      · exact ⟨_,b,e⟩
      exact ⟨_,c,e⟩
  simp only [f,ite_eq_right k]
  exact ⟨⟨_,a,Change.act_identity _ _⟩,⟨_,b,Change.act_identity _ _⟩,⟨_,c,Change.act_identity _ _⟩⟩

namespace NormalizedFrames

variable {G} (F : G.NormalizedFrames)

theorem finite_attachment (N : G.tree.Node) :
    ∃ a, FractionalLinear.act (F.change (G.tree.parent N)) (PLine.affine (G.attachment N)) =
      PLine.affine a := by
  rcases PLine.cases
      (FractionalLinear.act (F.change (G.tree.parent N)) (PLine.affine (G.attachment N))) with g|g
  · exact g
  exfalso
  have inj := (FractionalLinear.equiv (F.change (G.tree.parent N))).injective
  by_cases k : (G.tree.parent N).val = univ
  · have e : G.tree.parent N = G.tree.top hm := Subtype.ext k
    have h : PLine.affine (G.attachment N) = G.marks none :=
      inj (g.trans (by rw [e]; exact F.root.symm))
    exact G.free none N (((G.marked _ _ _).mpr ⟨e,h⟩).trans (G.incidence_flag N).symm)
  exact PLine.affine_ne_infty _ (inj (g.trans (F.fixed ⟨_,k⟩).symm))

end NormalizedFrames

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
