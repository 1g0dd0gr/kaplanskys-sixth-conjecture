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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionTransition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

open Models Universal RootComparison.Etale

variable {m : ℕ} {X Y Z : Site} {D E : Distance m}
namespace FromData
variable (hm : 2 ≤ m)

def allows (u : space X ⟶ Models.C m) {D : Distance m}
    (x : Axis X.unop D) (w : Homogeneous X.unop) : Prop :=
  ∃ (d : Data m X.unop) (p : Data.Moving d),
    sections hm X u = represent p ∧ x = axis d D ∧ w = coordinate p D

variable {hm} {u : space X ⟶ Models.C m} {x : Axis X.unop D} {y : Axis X.unop E}
  {w v : Homogeneous X.unop}

theorem allows.pull (h : allows hm u x w) (f : Y ⟶ X) :
    allows hm (send f ≫ u) (x.push f.unop.hom.toRingHom) (w.push f.unop.hom.toRingHom) := by
  obtain ⟨d,p,e,rfl,rfl⟩ := h
  exact ⟨_,p.push f.unop.hom.toRingHom,by rw [Models.natural,e,represent_pull],
    axis_push d D _,rfl⟩

theorem allows.mark (h : allows hm u x w) (i : Option (Fin m)) :
    allows hm (u ≫ Models.projection hm ≫ Models.marking hm i) x (x.val i) := by
  obtain ⟨d,p,e,rfl,rfl⟩ := h
  refine ⟨d,Data.Moving.marked d i,?_,rfl,rfl⟩
  rw [← Category.assoc,Models.marked,Models.projects,e,represented]
  exact (congrArg Subtype.val (embed_marked (S:=X) d i)).symm

theorem allows.linked (h : allows hm u x w) (g : allows hm u y v) :
    x.LocalLink y w v := by
  obtain ⟨d,p,k,rfl,rfl⟩ := h
  obtain ⟨e,q,l,rfl,rfl⟩ := g
  obtain ⟨hd,hp⟩ := (represent_iff (S:=X) p q).mp (k.symm.trans l)
  intro a b t
  apply localLink (X:=X) D E p a b
  intro S _ f r
  obtain ⟨P,hP,i,j⟩ := r
  exact t f ⟨P,hP,
    fun z => Form.congr (i z) (.refl _) ((axis_congr hd E z).push f),
    Form.congr j (.refl _) ((show (coordinate p E).Agree (coordinate q E) from hp E.ne).push f)⟩

variable (hm)

def system : System (Models.projection hm) (Models.marking hm) where
  allows := allows hm
  pull := fun h f => h.pull f
  mark := fun h i => h.mark i
  linked := fun h k => h.linked k
  enough {X} u := by
    obtain ⟨F,e⟩ := Quotient.exists_rep (sections hm X u)
    change F.value = _ at e
    refine ⟨F.base.domain,F.base.cover,?_⟩
    intro Y f h D
    exact ⟨_,_,_,F.moving f h,by rw [Models.natural,← e,local_value F f h],rfl,rfl⟩

end FromData

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
