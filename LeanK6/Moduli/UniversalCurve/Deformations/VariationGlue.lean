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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationRules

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

namespace Direction
variable [IsLocalRing X.unop] [Flat p.left] (d : Direction p F G)
variable {u : space Y ⟶ A} {b : Bool} (h : Above p u)

def matchesAt (u : space Y ⟶ A) (b : Bool) (z : Y.unop) :=
  ∀ {Z : Site} (f : Z ⟶ Y) (c : Cell F G) (g : Z ⟶ c.T), c.b = b →
    send f ≫ u = send g ≫ c.u → f.unop.hom z = g.unop.hom (d.coeff c)

def domains (u : space Y ⟶ A) (b : Bool) :=
  lifting {c : Cell F G | c.b = b} u

omit [IsLocalRing X.unop] [Flat p.left] in
theorem domains_cov (k : Parallel F G) (r : Has F u b x) :
    domains (G:=G) (F:=F) u b ∈ etaleTopology Y := by
  apply lifting_cover
  intro t
  obtain ⟨c,h,l⟩ := k.near _ b (r.mem t)
  exact ⟨c,l,h⟩

include h in
theorem lift (v : domains (G:=G) (F:=F) u b ∈ etaleTopology Y) :
    ∃ z, d.matchesAt u b z := by
  let J := domains (G:=G) (F:=F) u b
  have select {Z : Site} (f : Z ⟶ Y) (hf : J f) :
      ∃ a : Z.unop, ∃ (c : Cell F G) (g : Z ⟶ c.T),
        c.b = b ∧ send f ≫ u = send g ≫ c.u ∧ a = g.unop.hom (d.coeff c) := by
    obtain ⟨c,j,g,s⟩ := hf
    exact ⟨_,c,g,j,s,rfl⟩
  let val {Z : Site} (f : Z ⟶ Y) (hf : J f) := (select f hf).choose
  have eq {Z : Site} (f : Z ⟶ Y) (hf : J f) (c : Cell F G) (g : Z ⟶ c.T)
      (he : c.b = b) (l : send f ≫ u = send g ≫ c.u) :
      val f hf = g.unop.hom (d.coeff c) := by
    obtain ⟨w,m,t,h1,q⟩ := (select f hf).choose_spec
    have a := h.restrict f
    rw [h1] at a
    exact q.trans (d.same w c m g (h1.symm.trans l) a (t.trans he.symm))
  obtain ⟨z,hz⟩ := Frame.Transport.glue_scalar v val (by
    intro Z W f hf g
    have r := J.downward_closed hf g
    obtain ⟨c,j,k,e⟩ := hf
    rw [eq f ⟨c,j,k,e⟩ c k j e,eq _ r c (g ≫ k) j (by rw [send_comp,send_comp,Category.assoc,e,Category.assoc])]
    rfl)
  refine ⟨z,?_⟩
  intro Z f c g he l
  have hf : J f := ⟨c,he,g,l⟩
  exact (hz f hf).trans (eq f hf c g he l)

end Direction

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
