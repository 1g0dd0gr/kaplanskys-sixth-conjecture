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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

open Moduli Moduli.Tree

namespace Slice
variable {m r : ℕ} {T : Tree m} (V : T.Node)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def seamIdeal (T : Tree m) (r : ℕ) (D : Cut m) : Ideal (Ring T r) :=
  Ideal.span {(universal T r).sectionVal (.inr D)}

theorem seam_node (r : ℕ) : seamIdeal T r (Tree.cut V) = divisorIdeal V r := by
  rw [seamIdeal,section_node]
  rfl

theorem seam_off (r : ℕ) (D : Cut m) (h : D.val ∉ T.vertices) : seamIdeal T r D = ⊤ := by
  rw [seamIdeal,section_outside _ D h,Ideal.span_singleton_one]

theorem boundary_ideal (T : Tree m) (r : ℕ) [NeZero r] (D : Cut m) :
    (seamIdeal T 1 D).map (forgetMap T r).toRingHom = seamIdeal T r D ^ r ∧
    ((seamIdeal T 1 D).map (forgetMap T r).toRingHom).radical = seamIdeal T r D := by
  by_cases h : D.val ∈ T.vertices
  · have he (j : ℕ) : seamIdeal T j D = divisorIdeal (D.strand h) j := seam_node (D.strand h) j
    rw [he,he]
    exact ⟨divisor_power (D.strand h) r,pullback_reduced (D.strand h) r⟩
  · rw [seam_off _ D h,seam_off _ D h,Ideal.map_top,Ideal.top_pow,Ideal.radical_top]
    exact ⟨rfl,rfl⟩

abbrev ordinary (T : Tree m) (r : ℕ) (D : Cut m) : Ideal (Ring T r) :=
  (seamIdeal T 1 D).map (forgetMap T r).toRingHom

theorem evaluate_section (D : Cut m) (x : Slice T r R) :
    x.eval ((universal T r).sectionVal (.inr D)) = x.sectionVal (.inr D) := by
  by_cases h : D.val ∈ T.vertices
  · change x.eval ((universal T r).sectionVal (.inr (Tree.cut (D.strand h)))) =
      x.sectionVal (.inr (Tree.cut (D.strand h)))
    rw [section_node,section_node]
    exact eval_parameter _ _
  · rw [section_outside _ _ h,section_outside _ _ h,map_one]

def Contains (I : Ideal (Ring T r)) (x : Slice T r R) : Prop :=
  I ≤ RingHom.ker x.eval.toRingHom

theorem reduced_iff [NeZero r] (D : Cut m) (x : Slice T r R) :
    Contains (ordinary T r D).radical x ↔ x.frame.sectionVal (.inr D) = 0 := by
  rw [Contains,ordinary,(boundary_ideal T r D).2,seamIdeal,Ideal.span_singleton_le_iff_mem]
  change x.eval ((universal T r).sectionVal (.inr D)) = 0 ↔ _
  rw [evaluate_section]
  rfl

theorem coarse_iff [NeZero r] (D : Cut m) (x : Slice T r R) :
    Contains (ordinary T r D) x ↔ x.base.sectionAt (.inr D) = 0 := by
  rw [Contains,ordinary,(boundary_ideal T r D).1,seamIdeal,Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem]
  change x.eval ((universal T r).sectionVal (.inr D) ^ r) = 0 ↔ _
  have h : x.sectionVal (.inr D) ^ r = x.base.sectionAt (.inr D) :=
    (one_mul _).symm.trans (x.frame.power (.inr D))
  rw [map_pow,evaluate_section,h]

end Slice

end LeanK6.Divisibility.RootAlgebra
end
