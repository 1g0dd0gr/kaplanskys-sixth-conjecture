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

namespace RationalTree

open Geometry ProjectiveLine
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {q : B ⟶ space (spec K)}
variable {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable {r : Option (Fin m) → (space (spec K) ⟶ B)}
variable (G : RationalTree hm p s) (u : A ≅ B)
variable (b : u.hom ≫ q = p) (l : ∀ i, s i ≫ u.hom = r i)

abbrev along (V : G.tree.Vertex) := G.branch V ≫ u.hom

theorem onto : Function.Surjective u.hom.left := by
  intro x
  exact ⟨u.inv.left x,congrArg (fun a : B ⟶ B => a.left x) u.inv_hom_id⟩

theorem inj : Function.Injective u.hom.left := by
  have e (x : A.left) : u.inv.left (u.hom.left x) = x :=
    congrArg (fun a : A ⟶ A => a.left x) u.hom_inv_id
  exact Function.LeftInverse.injective e

theorem transports (N : G.tree.Node) :
    IsPullback (constant PLine.infinity).left
      (constant (PLine.affine (G.attachment N))).left (G.along u N.val).left
      (G.along u (G.tree.parent N)).left := by
  exact (G.meet N).of_iso (.refl _) (.refl _) (.refl _) ((Over.forget _).mapIso u)
    (by simp) (by simp) (by rw [Iso.refl_hom,Category.id_comp];rfl)
    (by rw [Iso.refl_hom,Category.id_comp];rfl)

theorem incident (V W : G.tree.Vertex) (e : V ≠ W) (v : ¬ touching G.tree V W) :
    Disjoint (Set.range (G.along u V).left) (Set.range (G.along u W).left) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,k⟩
  have t : (G.branch W).left y = (G.branch V).left x := inj u k
  exact Set.disjoint_left.mp (G.separate V W e v) ⟨x,rfl⟩ ⟨y,t⟩

include l in
theorem moves_flag (V : G.tree.Vertex) (z : PLine K) (h : flagged (T:=G.tree) G.branch s V z) :
    flagged (T:=G.tree) (G.along u) r V z := by
  rcases h with ⟨i,k⟩ | ⟨N,k⟩
  · exact .inl ⟨i,by rw [← l,k,Category.assoc]⟩
  · exact .inr ⟨N,by rw [along,along,← Category.assoc,k,Category.assoc]⟩

def move : RationalTree hm q r where
  reduced := by
    have : AlgebraicGeometry.IsReduced ((Over.forget _).obj A) := G.reduced
    exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso u).inv
  connected := by
    have := G.connected
    exact (onto u).connectedSpace u.hom.left.continuous
  tree := G.tree
  branch := G.along u
  over V := by rw [along,Category.assoc,b,G.over]
  closed V := by
    have := G.closed V
    change IsClosedImmersion ((G.branch V).left ≫ ((Over.forget _).mapIso u).hom)
    infer_instance
  cover x := by
    obtain ⟨y,rfl⟩ := onto u x
    obtain ⟨V,z,rfl⟩ := G.cover y
    exact ⟨V,z,rfl⟩
  separate := G.incident u
  attachment := G.attachment
  meet := G.transports u
  nodes := by
    intro N M e
    apply G.nodes
    apply (cancel_mono u.hom).mp
    simpa only [along,Category.assoc] using e
  marks := G.marks
  marked i V z := by
    rw [← l,along,← Category.assoc,cancel_mono,G.marked]
  free i N := by
    rw [← l,along,← Category.assoc,Ne,cancel_mono]
    exact G.free i N
  stable V := by
    obtain ⟨a,c,d⟩ := G.stable V
    exact ⟨G.moves_flag u l V _ a,G.moves_flag u l V _ c,G.moves_flag u l V _ d⟩

end RationalTree

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
