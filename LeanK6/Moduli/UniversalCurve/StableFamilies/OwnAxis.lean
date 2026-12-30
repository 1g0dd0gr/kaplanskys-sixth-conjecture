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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.MapsOfLines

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

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

theorem constant_over (z : PLine K) :
    (constant z).left ≫ (ProjectiveLine.proj (spec K)).left = 𝟙 _ :=
  congrArg (fun f : space (spec K) ⟶ space (spec K) => f.left) (constant_base z)

theorem branch_over :
    (branch hm d V).left ≫ (π hm d).left = (proj (spec K)).left :=
  congrArg (fun f : line (spec K) ⟶ space (spec K) => f.left) (branch_base hm d V)

theorem collapsed {V W : Vtx d} (k : W ≠ V) :
    ∃ z : PLine K, branch hm d W ≫ screen hm d V = proj (spec K) ≫ constant z := by
  by_cases v : W.val ⊆ V.val
  · have e := ssubset_of_subset_of_ne v (fun h => k (Subtype.ext h))
    exact ⟨_,screen_above hm d W V e⟩
  exact ⟨_,screen_outside hm d W V v⟩

abbrev pt (z : PLine K) := (constant z).left (IsLocalRing.closedPoint K)

variable [IsAlgClosed K]

theorem pt_injective : Function.Injective (pt (K:=K)) := by
  intro z w e
  have : LocallyOfFiniteType (proj (spec K)).left := lft le_rfl (standard K)
  have t : (constant z).left = (constant w).left :=
    ext_of_apply_closedPoint_eq (K:=K) (proj (spec K)).left (constant_over z) (constant_over w) e
  exact (ofPair (𝟙 (spec K))).injective (Subtype.ext (over_ext t))

omit [IsAlgClosed K] in
theorem collapsed_apply {V W : Vtx d} (z : PLine K)
    (h : branch hm d W ≫ screen hm d V = proj (spec K) ≫ constant z)
    (x : (Geometry.curve hm d).left) (k : x ∈ locus hm d W) :
    (screen hm d V).left x = pt z := by
  obtain ⟨y,rfl⟩ := k
  have t : (screen hm d V).left ((branch hm d W).left y) =
      (constant z).left ((proj (spec K)).left y) :=
    congrArg (fun a : line (spec K) ⟶ line (spec K) => a.left y) h
  have e : (proj (spec K)).left y = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α:=PrimeSpectrum K) _ _
  exact t.trans (congrArg (constant z).left e)

theorem determined_by_axis (u : (line (spec K)).left ⟶ (Geometry.curve hm d).left)
    (a : u ≫ (π hm d).left = (proj (spec K)).left)
    (e : ∀ z : PLine K, (screen hm d V).left (u (pt z)) = pt z) :
    u = (branch hm d V).left := by
  obtain ⟨W,t⟩ := image_in_branch hm d u
  have k : W = V := by
    by_contra ne
    obtain ⟨w,h⟩ := collapsed hm d ne
    have l (z : PLine K) : z = w := pt_injective ((e z).symm.trans
      (collapsed_apply hm d w h _ (t ⟨_,rfl⟩)))
    exact PLine.affine_ne_infty (0 : K) ((l _).trans (l _).symm)
  subst W
  have := FamilyOf.proper (X:=spec K) hm d
  have : LocallyOfFiniteType (u ≫ (π hm d).left) := a.symm ▸ lft le_rfl (standard K)
  have : AlgebraicGeometry.IsReduced (line (spec K)).left := reduced le_rfl (standard K)
  apply AlgebraicGeometry.ext_of_apply_eq (K:=K) (π hm d).left Set.univ
    isOpen_univ.isLocallyClosed dense_univ _ (a.trans (branch_over hm d V).symm)
  intro y _ hy
  obtain ⟨z,rfl⟩ := line_point y hy
  exact (retract hm d V (t ⟨pt z,rfl⟩)).symm.trans (congrArg (branch hm d V).left (e z))

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
