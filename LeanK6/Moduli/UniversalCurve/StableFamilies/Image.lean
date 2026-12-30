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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Indexed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

def locus : Set (Geometry.curve hm d).left := Set.range (branch hm d V).left

theorem isClosed_locus : IsClosed (locus hm d V) := by
  have := closed hm d V
  exact (branch hm d V).left.isClosedEmbedding.isClosed_range

theorem retract {x : (Geometry.curve hm d).left} (h : x ∈ locus hm d V) :
    (branch hm d V).left ((screen hm d V).left x) = x := by
  obtain ⟨y,rfl⟩ := h
  have e : (screen hm d V).left ((branch hm d V).left y) = y :=
    congrArg (fun a : line (spec K) ⟶ line (spec K) => a.left y) (screen_self hm d V)
  rw [e]

theorem lft : LocallyOfFiniteType (π hm d).left := by
  have := FamilyOf.proper (X:=spec K) hm d
  infer_instance

variable [IsAlgClosed K]

theorem joint (x : (Geometry.curve hm d).left) :
    ∃ V : Vtx d, x ∈ locus hm d V := by
  have := lft hm d
  apply Set.mem_iUnion.mp
  apply Rational.covers (π hm d)
    (isClosed_iUnion_of_finite (isClosed_locus hm d)).isOpen_compl.isLocallyClosed
  intro u
  obtain ⟨V,z,h⟩ := through_branch hm d u
  exact Set.mem_iUnion.mpr ⟨V,(constant z).left (IsLocalRing.closedPoint K),
    congrArg (fun a : space (spec K) ⟶ Geometry.curve hm d => a.left (IsLocalRing.closedPoint K))
      h.symm⟩

theorem branch_test (u : Rational.Point (π hm d)) :
    u.val.left (IsLocalRing.closedPoint K) ∈ locus hm d V ↔
      ∃ w : PLine K, u.val = constant w ≫ branch hm d V := by
  constructor
  · intro h
    have := lft hm d
    let a := u.comp (screen hm d V ≫ branch hm d V)
      (by rw [Category.assoc,branch_base,screen_base])
    have e : a = u :=
      (Rational.closed (π hm d)).injective (Subtype.ext (retract hm d V h))
    have t : u.val = (u.val ≫ screen hm d V) ≫ branch hm d V := by
      rw [Category.assoc]
      exact congrArg Subtype.val e.symm
    obtain ⟨p,rfl⟩ := (indexed hm d).surjective u
    rw [indexed_apply,screen_point] at t
    exact ⟨Components.position d (RingHom.id K) V p,t⟩
  · rintro ⟨w,h⟩
    exact ⟨(constant w).left (IsLocalRing.closedPoint K),
      congrArg (fun a : space (spec K) ⟶ Geometry.curve hm d => a.left (IsLocalRing.closedPoint K))
        h.symm⟩

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
