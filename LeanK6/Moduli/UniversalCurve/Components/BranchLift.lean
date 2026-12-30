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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.IncidenceGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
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

structure Lifts (hm : 2 ≤ m) (d : Data m K) {P : Scheme.{0}}
    (f : P ⟶ (Geometry.curve hm d).left) where
  map : ∀ _ : Vtx d, (line (spec K)).left ⟶ P
  cover : ∀ x : P, ∃ V, x ∈ Set.range (map V)
  commute : ∀ V, map V ≫ f = (branch hm d V).left
  meet : ∀ N : Edge d,
    (constant (PLine.infinity (R:=K))).left ≫ map N.val =
      (constant (PLine.affine (attaching d N))).left ≫ map (upper d N)

namespace Lifts
variable {P : Scheme.{0}} {hm : 2 ≤ m} {d : Data m K}
variable {f : P ⟶ (Geometry.curve hm d).left} (L : Lifts hm d f)

theorem apply_map (V : Vtx d) (y : (line (spec K)).left) :
    f (L.map V y) = (branch hm d V).left y :=
  congrArg (fun g : (line (spec K)).left ⟶ (Geometry.curve hm d).left => g y) (L.commute V)

theorem adjacent_eq (N : Edge d) {x y : (line (spec K)).left}
    (h : (branch hm d N.val).left x = (branch hm d (upper d N)).left y) :
    L.map N.val x = L.map (upper d N) y := by
  obtain ⟨z,hx,hy⟩ := Scheme.exists_preimage_of_isPullback (intersection_scheme hm d N) x y h
  rw [← hx,← hy]
  exact congrArg (fun g : (space (spec K)).left ⟶ P => g z) (L.meet N)

variable [IsAlgClosed K]
include L

theorem bijective : Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨V,u,rfl⟩ := L.cover x
    obtain ⟨W,v,rfl⟩ := L.cover y
    rw [L.apply_map,L.apply_map] at h
    by_cases e : V = W
    · subst W
      have := closed hm d V
      exact congrArg (L.map V) ((branch hm d V).left.isClosedEmbedding.injective h)
    rcases shared hm d V W e ⟨u,rfl⟩ ⟨v,h.symm⟩ with ⟨N,rfl,rfl⟩|⟨N,rfl,rfl⟩
    · exact L.adjacent_eq N h
    · exact (L.adjacent_eq N h.symm).symm
  · intro x
    obtain ⟨V,y,rfl⟩ := joint hm d x
    exact ⟨L.map V y,L.apply_map V y⟩

end Lifts

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
