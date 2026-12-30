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

public import LeanK6.Moduli.UniversalCurve.Fibers.GeometricValues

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

theorem component_id (V : Vtx d) : (L.a V).hom = 𝟙 _ := by
  refine ProjectiveLine.rigid _ (L.over V) ?_ ?_ (L.output V)
  · have h := L.marked_value V (first V) (first_mem _)
    have l : first (L.v V) = first V := tree_first hm L.v L.edges L.marks V
    rw [Components.zero,← l,Components.zero] at h
    exact h
  have h := L.marked_value V (second V) (anchors V).right
  have l : second (L.v V) = second V := tree_second hm L.v L.edges L.marks V
  rw [Components.one,← l,Components.one] at h
  exact h

theorem value_eq (V : Vtx d) (i : Fin m) (h : i ∈ V.val) :
    d.pos V i = d'.pos (L.v V) i := by
  have g := L.marked_value V i h
  rw [L.component_id,Category.comp_id] at g
  exact Fixing.constant_injective g

theorem domain_eq {i j : Fin m} (h : i ≠ j) : domain d' i j = domain d i j := by
  rw [Components.domain_eq d' h,Components.domain_eq d h]
  exact tree_join hm L.v L.edges L.marks i j h

theorem read_eq {i j k : Fin m} (h : i ≠ j) (hk : k ∈ domain d i j) :
    d.read i k j = d'.read i k j := by
  let V : Vtx d := ⟨domain d i j,(fork_domain d h).vertex⟩
  have f : (reconstruct d).Fork V.val i j := fork_domain d h
  have g : (reconstruct d').Fork (L.v V).val i j := (tree_fork hm L.v L.edges L.marks V i j).mpr f
  have l : k ∈ (L.v V).val := by rw [L.vertex];exact hk
  have v := L.value_eq V k hk
  rw [(adapted d).affine f hk,(adapted d').affine g l,← L.value_eq V i f.left,
    ← L.value_eq V j f.right] at v
  exact mul_left_cancel₀ ((adapted d).unit f).ne_zero (add_left_cancel v)

theorem relation : d.Rel d' := by
  intro i k j
  by_cases h : i = j
  · subst j
    rw [d.diag,d'.diag,zero_mul,zero_mul]
  by_cases a : k ∈ domain d i j
  · have b : k ∈ domain d' i j := (L.domain_eq h).symm ▸ a
    rw [Data.Field.finite d a,Data.Field.finite d' b,Data.Field.screen,Data.Field.screen,L.read_eq h a]
    ring
  have b : k ∉ domain d' i j := (L.domain_eq h).symm ▸ a
  rw [outside d a,outside d' b,mul_zero,mul_zero]

end TreeIsomorphism

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
