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

public import LeanK6.Moduli.UniversalCurve.Components.TreeRigidity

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
variable (edges : ∀ V W, touching T V W ↔ touching U (e V) (e W))
variable (marks : ∀ i, e (T.platform hm i) = U.platform hm i)

private theorem choose_same {p q : Fin m → Prop} (hp : ∃ i, p i) (hq : ∃ i, q i)
    (h : ∀ i, p i ↔ q i) : hp.choose = hq.choose := by
  have eq : p = q := funext fun i => propext (h i)
  subst q
  rfl

include edges marks

theorem tree_vertices : U.vertices = T.vertices := by
  ext V
  constructor
  · intro h
    obtain ⟨W,r⟩ := e.surjective ⟨V,h⟩
    have a : V = W.val := (congrArg Subtype.val r).symm.trans (tree_rigidity hm e edges marks W)
    exact a.symm ▸ W.property
  intro h
  have a : (e ⟨V,h⟩).val = V := tree_rigidity hm e edges marks ⟨V,h⟩
  exact a ▸ (e ⟨V,h⟩).property

theorem tree_join (i j : Fin m) (h : i ≠ j) : U.join i j = T.join i j := by
  have v := tree_vertices hm e edges marks
  have c : T.Contraction U := v.subset
  exact c.equal (T.fork h) (v.symm ▸ (T.fork h).vertex)

theorem tree_fork (V : T.Vertex) (i j : Fin m) :
    U.Fork (e V).val i j ↔ T.Fork V.val i j := by
  rw [tree_rigidity hm e edges marks]
  constructor
  · intro f
    have h := T.fork f.ne
    rwa [← tree_join hm e edges marks i j f.ne,f.join_eq] at h
  intro f
  have h := U.fork f.ne
  rwa [tree_join hm e edges marks i j f.ne,f.join_eq] at h

theorem tree_canonical (V : T.Vertex) (i : Fin m) : Canonical (e V) i ↔ Canonical V i := by
  have h := tree_rigidity hm e edges marks V
  constructor
  · intro a
    refine ⟨h ▸ a.1,fun j hj g => a.2 j (h.symm ▸ hj) ?_⟩
    by_contra n
    exact ((tree_fork hm e edges marks V j i).mp ⟨(e V).property,h.symm ▸ hj,a.1,n⟩).split g
  intro a
  refine ⟨h.symm ▸ a.1,fun j hj g => a.2 j (h ▸ hj) ?_⟩
  by_contra n
  exact ((tree_fork hm e edges marks V j i).mpr ⟨V.property,h ▸ hj,a.1,n⟩).split g

theorem tree_first (V : T.Vertex) : first (e V) = first V := by
  have h := tree_rigidity hm e edges marks V
  exact le_antisymm (first_le (h.symm ▸ first_mem V)) (first_le (h ▸ first_mem (e V)))

theorem tree_second (V : T.Vertex) : second (e V) = second V := by
  apply choose_same (second_exists (e V)) (second_exists V)
  intro i
  rw [tree_canonical hm e edges marks,tree_first hm e edges marks,tree_fork hm e edges marks]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
