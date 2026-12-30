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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Image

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

variable [IsAlgClosed K]

theorem indexed_eq {x y : Data.Curve d} :
    (indexed hm d x).val = (indexed hm d y).val ↔ x = y :=
  ⟨fun e => (indexed hm d).injective (Subtype.ext e),fun e => congrArg (fun w => (indexed hm d w).val) e⟩

def Adjacent : Prop :=
  (∃ N : Edge d, V = N.val ∧ W = upper d N) ∨ (∃ N : Edge d, W = N.val ∧ V = upper d N)

theorem separate (hne : V ≠ W) (h : ¬ Adjacent d V W) :
    Disjoint (locus hm d V) (locus hm d W) := by
  have := lft hm d
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Rational.of_closed_locus (π hm d)
    ((isClosed_locus hm d V).inter (isClosed_locus hm d W)).isLocallyClosed
  intro u e
  obtain ⟨z,r⟩ := (branch_test hm d V u).mp e.1
  obtain ⟨w,s⟩ := (branch_test hm d W u).mp e.2
  rw [← indexed_component] at r s
  have eq := (indexed_eq hm d).mp (r.symm.trans s)
  apply h
  rcases (intersection d (RingHom.id K) hne).mp eq with
    ⟨N,l,t,_,_⟩|⟨N,l,t,_,_⟩
  · exact .inl ⟨N,l,t⟩
  · exact .inr ⟨N,l,t⟩

theorem mark_position (i : Option (Fin m)) (w : PLine K) :
    FamilyOf.mark (X:=spec K) hm d i = constant w ≫ branch hm d V ↔
      V = (Data.Field.reconstruct d).platform hm i ∧ w = labelPosition d (RingHom.id K) hm i := by
  rw [← indexed_mark,← indexed_component,indexed_eq]
  exact unique_platform d (RingHom.id K) hm i

theorem mark_smooth (i : Option (Fin m)) (N : Edge d) :
    FamilyOf.mark (X:=spec K) hm d i ≠ node hm d N := by
  rw [← indexed_mark,← indexed_node,Ne,indexed_eq]
  exact mark_ne_junction d (RingHom.id K) i N

theorem injective_nodes : Function.Injective (node hm d) := by
  intro N M h
  rw [← indexed_node,← indexed_node,indexed_eq] at h
  exact junction_injective d (RingHom.id K) h

omit [IsAlgClosed K] in
theorem injective_markings : Function.Injective (FamilyOf.mark (X:=spec K) hm d) :=
  fun _ _ h => Pull.marks_distinct hm (FamilyOf.base (X:=spec K) hm d) (𝟙 _)
    (congrArg (fun w => 𝟙 _ ≫ w) h)

def special (z : PLine K) : Prop :=
  (∃ i, FamilyOf.mark (X:=spec K) hm d i = constant z ≫ branch hm d V) ∨
    ∃ N, node hm d N = constant z ≫ branch hm d V

theorem special_of {z : PLine K} (h : Special d (RingHom.id K) V z) :
    special hm d V z := by
  rcases h with ⟨i,e⟩ | ⟨N,e⟩
  · exact .inl ⟨i,by rw [← indexed_mark,← indexed_component,indexed_eq]; exact e⟩
  · exact .inr ⟨N,by rw [← indexed_node,← indexed_component,indexed_eq];exact e⟩

theorem three_special :
    special hm d V (PLine.affine 0) ∧ special hm d V (PLine.affine 1) ∧
      special hm d V PLine.infinity := by
  obtain ⟨x,y,z⟩ := stable d (RingHom.id K) hm V
  exact ⟨special_of hm d V x,special_of hm d V y,special_of hm d V z⟩

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
