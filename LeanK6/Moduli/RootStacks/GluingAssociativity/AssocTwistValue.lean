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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocTwist

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 118000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Framed Moduli Moduli.Grafted Sew Sew.Band

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
    (J : Join t s n a)


theorem value_twist (X : On t r S) (Y : On s r S) (z : rootsOfUnity r S.unop) (k : Index n) :
    value (twist J X Y z) k = if k = node J then z.val else 1 := by
  have e : Ratios.Line.inertia (twist J X Y z) k = if k = node J then z else 1 := by
    rw [twist,projected_character,funext (inertia_rotation _ _ _),funext (Ratios.Line.inertia_id _)]
    exact role_twist J z k
  rw [value,e]
  split <;> rfl


theorem twist_injective (X : On t r S) (Y : On s r S) :
    Function.Injective (twist J X Y) := by
  intro z w e
  have h := congrArg (value · (node J)) e
  rw [value_twist,value_twist,ite_eq_left rfl,ite_eq_left rfl] at h
  exact Subtype.ext h

def fixedOutside {X : On n r S} (u : X ⟶ X) : Prop :=
  ∀ k, k ≠ node J → value u k = 1

theorem twist_iff {X : On t r S} {Y : On s r S} (u : result J X Y ⟶ result J X Y) :
    fixedOutside J u ↔ ∃! z, twist J X Y z = u := by
  constructor
  · intro h
    let z := Ratios.Line.inertia u (node J)
    have e : twist J X Y z = u := by
      refine value_ext fun k => ?_
      rw [value_twist]
      split
      · subst k; rfl
      · exact (h _ ‹_›).symm
    exact ⟨z,e,fun w g => twist_injective J X Y (g.trans e.symm)⟩
  · rintro ⟨z,rfl,_⟩ k hk
    rw [value_twist,ite_eq_right hk]

theorem ambiguity {X : On t r S} {Y : On s r S} {Z : On n r S} (u v : Z ⟶ result J X Y)
    (h : fixedOutside J (inv u ≫ v)) : ∃! z, u ≫ twist J X Y z = v := by
  obtain ⟨z,e,k⟩ := (twist_iff J _).mp h
  exact ⟨z,(congrArg (u ≫ ·) e).trans (IsIso.hom_inv_id_assoc _ _),
    fun w g => k _ ((congrArg (inv u ≫ ·) g).symm.trans (IsIso.inv_hom_id_assoc _ _)).symm⟩

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
