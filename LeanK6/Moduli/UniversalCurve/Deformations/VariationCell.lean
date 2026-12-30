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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationCoordinate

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


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

theorem Parallel.eq_iff (h : Parallel F G) (r : Has F u b x) (s : Has G u b y) :
    u ≫ F = u ≫ G ↔ x = y := by
  refine ⟨fun e => (r.change e).unique s,?_⟩
  intro e
  obtain ⟨f,r⟩ := r
  obtain ⟨g,s⟩ := s
  subst y
  have w : f = g := by
    apply send_injective
    rw [← ProjectiveLine.over b (X:=S) (Y:=Y) ⟨f,x⟩,← ProjectiveLine.over b (X:=S) (Y:=Y) ⟨g,x⟩]
    rw [← r,← s,Category.assoc,Category.assoc,h.over]
  rw [r,s,w]

theorem Parallel.pull (h : Parallel F G) (j : B ⟶ A) : Parallel (j ≫ F) (j ≫ G) :=
  ⟨by rw [Category.assoc,Category.assoc,h.over],fun x => h.same (j.left x)⟩

structure Cell (F G : A ⟶ line S) where
  T : Site
  u : space T ⟶ A
  opened : IsOpenImmersion u.left
  b : Bool
  x : T.unop
  y : T.unop
  first : Has F u b x
  other : Has G u b y

attribute [instance] Cell.opened

def Cell.gap (c : Cell F G) := c.y - c.x

theorem Cell.test (c : Cell F G) (h : Parallel F G) (g : Z ⟶ c.T) :
    (send g ≫ c.u) ≫ F = (send g ≫ c.u) ≫ G ↔ g.unop.hom c.gap = 0 := by
  rw [h.eq_iff (c.first.restrict g) (c.other.restrict g),Cell.gap,map_sub,sub_eq_zero,eq_comm]

theorem Parallel.near (h : Parallel F G) (a : A.left) (b : Bool)
    (w : F.left a ∈ region S b) :
    ∃ c : Cell F G, a ∈ Set.range c.u.left ∧ c.b = b := by
  let D : A.left.Opens := F.left ⁻¹ᵁ ⟨_,region_open S b⟩
  obtain ⟨R,z,o,m,k⟩ := Scheme.exists_affine_mem_range_and_range_subset (show a ∈ D from w)
  let j := overSite (A:=A) z
  have e (t : (space (asSite (A:=A) z)).left) : F.left (j.left t) ∈ region S b := k ⟨t,rfl⟩
  obtain ⟨x,hx⟩ := has_of_mem e
  obtain ⟨y,hy⟩ := has_of_mem (F:=G) (u:=j) (b:=b) (fun t => (h.same _).symm ▸ e t)
  exact ⟨⟨_,j,o,b,x,y,hx,hy⟩,m,rfl⟩

theorem Parallel.cover (h : Parallel F G) (a : A.left) :
    ∃ c : Cell F G, a ∈ Set.range c.u.left := by
  obtain ⟨b,x,k⟩ := ProjectiveLine.joint (F.left a)
  obtain ⟨c,g,_⟩ := h.near a b ⟨x,k⟩
  exact ⟨c,g⟩

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
