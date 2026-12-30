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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionRead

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

namespace FamilyOf

open ProjectiveLine
variable {m : ℕ} (hm : 2 ≤ m) (d d' : Data m X.unop)

theorem locally_both (u : space Y ⟶ curve hm d) (v : space Y ⟶ curve hm d')
    (a : u ≫ π hm d = v ≫ π hm d') :
    ∃ P : Sieve Y, P ∈ etaleTopology Y ∧ ∀ {Z : Site} (g : Z ⟶ Y), P g →
      ∃ (f : Z ⟶ X) (p : Data.Moving (imageOf d f)) (p' : Data.Moving (imageOf d' f)),
        send g ≫ u = raw hm d f (Data.Moving.point p) ∧
        send g ≫ v = raw hm d' f (Data.Moving.point p') := by
  obtain ⟨k,e⟩ := send_surjective (u ≫ π hm d)
  obtain ⟨P,r,h⟩ := locally hm d k ⟨u,e.symm⟩
  obtain ⟨P',r',h'⟩ := locally hm d' k ⟨v,(e.trans a).symm⟩
  refine ⟨P ⊓ P',etaleTopology.intersection_covering r r',?_⟩
  intro Z g l
  obtain ⟨b,t⟩ := h g l.1
  obtain ⟨b',t'⟩ := h' g l.2
  obtain ⟨p,rfl⟩ := Quotient.exists_rep b
  obtain ⟨p',rfl⟩ := Quotient.exists_rep b'
  exact ⟨g ≫ k,p,p',congrArg Subtype.val t,congrArg Subtype.val t'⟩

theorem project_of_total (u : space Y ⟶ curve hm d) (v : space Y ⟶ curve hm d')
    (a : u ≫ π hm d = v ≫ π hm d') (h : u ≫ total hm d = v ≫ total hm d')
    (D : Distance m) :
    u ≫ projectTo hm d D.ne = v ≫ projectTo hm d' D.ne := by
  obtain ⟨P,t,w⟩ := locally_both hm d d' u v a
  apply Models.separated t
  intro Z g l
  obtain ⟨f,p,p',b,c⟩ := w g l
  have e := congrArg (send g ≫ ·) h
  rw [← Category.assoc,← Category.assoc,b,c] at e ⊢
  exact ((read_total hm d d' f p p').mp e).2 D

theorem total_of_project (u : space Y ⟶ curve hm d) (v : space Y ⟶ curve hm d')
    (a : u ≫ π hm d = v ≫ π hm d') (h : d.Rel d')
    (b : ∀ D : Distance m, u ≫ projectTo hm d D.ne = v ≫ projectTo hm d' D.ne) :
    u ≫ total hm d = v ≫ total hm d' := by
  obtain ⟨P,t,w⟩ := locally_both hm d d' u v a
  apply Models.separated t
  intro Z g l
  obtain ⟨f,p,p',c,r⟩ := w g l
  rw [← Category.assoc,← Category.assoc,c,r]
  refine (read_total hm d d' f p p').mpr ⟨h.push _,?_⟩
  intro D
  rw [← c,← r,Category.assoc,Category.assoc,b]

end FamilyOf

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
