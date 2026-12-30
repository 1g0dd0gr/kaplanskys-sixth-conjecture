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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.CutGraph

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

variable {P : Scheme.{0}}

structure Lines (d : Data m K) (a : P ⟶ (space (spec K)).left) where
  map : ∀ _ : Vtx d, (line (spec K)).left ⟶ P
  base : ∀ V, map V ≫ a = (proj (spec K)).left
  cover : ∀ x : P, ∃ V, x ∈ Set.range (map V)

namespace Lines

variable {d : Data m K} {a : P ⟶ (space (spec K)).left} (D : Lines d a)
variable {hm : 2 ≤ m} {f : P ⟶ (Geometry.curve hm d).left}
variable (h : ∀ V, D.map V ≫ f = (branch hm d V).left)

include h

theorem closed_map [IsSeparated f] (V : Vtx d) : IsClosedImmersion (D.map V) := by
  have : IsClosedImmersion (D.map V ≫ f) := (h V).symm ▸ closed hm d V
  exact IsClosedImmersion.of_comp (D.map V) f

theorem map_branch (V : Vtx d) (x : (line (spec K)).left) :
    f (D.map V x) = (branch hm d V).left x :=
  congrArg (fun g : (line (spec K)).left ⟶ (Geometry.curve hm d).left => g x) (h V)

variable [IsAlgClosed K] [IsSeparated f] [PreconnectedSpace P]

theorem touches (N : Edge d) :
    ∃ x y : (line (spec K)).left, D.map N.val x = D.map (upper d N) y := by
  obtain ⟨V,W,z,l,r,v,w⟩ := crossing_sets (fun V => Set.range (D.map V))
    (fun V => by have := D.closed_map h V;exact (D.map V).isClosedEmbedding.isClosed_range)
    D.cover (fun V => ⟨_,pt (PLine.infinity (R:=K)),rfl⟩)
    (fun V => V.val ⊆ N.val.val) N.val (upper d N) (Subset.rfl) (ascend d N).2
  have ne : V ≠ W := fun e => r (e ▸ l)
  obtain ⟨x,hx⟩ := v
  obtain ⟨y,hy⟩ := w
  have hl : f z ∈ locus hm d V := ⟨x,(D.map_branch h V x).symm.trans (congrArg f hx)⟩
  have hr : f z ∈ locus hm d W := ⟨y,(D.map_branch h W y).symm.trans (congrArg f hy)⟩
  obtain ⟨rfl,rfl⟩ := cut_edge d V W N l r (shared hm d V W ne hl hr)
  exact ⟨x,y,hx.trans hy.symm⟩

theorem glued [LocallyOfFiniteType a] (N : Edge d) :
    (constant (PLine.infinity (R:=K))).left ≫ D.map N.val =
      (constant (PLine.affine (attaching d N))).left ≫ D.map (upper d N) := by
  obtain ⟨x,y,e⟩ := D.touches h N
  have t : (branch hm d N.val).left x = (branch hm d (upper d N)).left y :=
    (D.map_branch h _ _).symm.trans ((congrArg f e).trans (D.map_branch h _ _))
  obtain ⟨z,hx,hy⟩ := Scheme.exists_preimage_of_isPullback (intersection_scheme hm d N) x y t
  apply ext_of_apply_closedPoint_eq (K:=K) a
  · rw [Category.assoc,D.base,constant_over]
    rfl
  · rw [Category.assoc,D.base,constant_over]
    rfl
  · have k : z = IsLocalRing.closedPoint K := Subsingleton.elim (α:=PrimeSpectrum K) _ _
    subst z
    rw [← hx,← hy] at e
    exact e

def lifts [LocallyOfFiniteType a] : Lifts hm d f :=
  ⟨D.map,D.cover,h,D.glued h⟩

end Lines

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
