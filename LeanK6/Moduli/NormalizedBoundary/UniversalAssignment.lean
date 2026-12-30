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

public import LeanK6.Moduli.NormalizedBoundary.UniversalCharts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

namespace Charts

variable {F : X ⟶ (roots m r).diagram} {C : Charts X}

structure Assignment (C : Charts X) (F : X ⟶ (roots m r).diagram) where
  label : C.I → Cut m
  generic : ∀ i, Vanishes (label i) ((value F (C.obj i)).restrict (genericMap (C.base i)))
  compatible : ∀ i j, C.Meet i j → label i = label j

def record (C : Charts X) (p : System F) : C.Assignment F where
  label i := (labels _ (p.point (C.obj i))).val
  generic i := (labels _ (p.point (C.obj i))).property
  compatible := by
    rintro i j ⟨S,_,a,b,⟨u⟩⟩
    have h := p.agree u.hom
    rw [p.base,p.base,label_spec (p.point (C.obj i)),label_spec (p.point (C.obj j)),
      Components.pull_oneAt,Components.pull_oneAt] at h
    exact Components.oneAt_unique h

theorem record_label (p : System F) {x : Test X S} {f : T ⟶ S} {i : C.I}
    (h : C.Hit x f i) :
    (p.point x).val.pull f = Components.oneAt T.unop ((C.record p).label i) := by
  obtain ⟨a,⟨e⟩⟩ := h
  rw [← p.base,← p.agree e.hom,p.base,label_spec,Components.pull_oneAt]
  rfl

namespace Assignment

@[ext] theorem ext {p q : C.Assignment F} (e : ∀ i, p.label i = q.label i) : p = q := by
  have h := funext e
  cases p
  cases q
  congr

variable (a : C.Assignment F)

theorem vanishes (i : C.I) : Vanishes (a.label i) (value F (C.obj i)) :=
  (generic_iff _ _).mp (a.generic i)

theorem at_hit {x : Test X S} {f : T ⟶ S} {i : C.I} (h : C.Hit x f i) :
    Vanishes (a.label i) ((value F x).restrict f) := by
  obtain ⟨g,⟨u⟩⟩ := h.arrow F
  exact Vanishes.change (Vanishes.pull (a.vanishes i) g) u

def localPoint (x : Test X S) (f : T ⟶ S) (h : C.sieve x f) :
    Fiber ((value F x).restrict f) :=
  (chosen (a.label h.choose) _ ((vanishes_iff _ _).mp (a.at_hit h.choose_spec))).point

theorem localPoint_val (x : Test X S) (f : T ⟶ S) (h : C.sieve x f)
    {i : C.I} (k : C.Hit x f i) :
    (a.localPoint x f h).val = Components.oneAt T.unop (a.label i) := by
  rcases subsingleton_or_nontrivial T.unop with z|z
  · exact Components.ext fun _ => Subsingleton.elim _ _
  exact congrArg (Components.oneAt T.unop) (a.compatible _ _ (h.choose_spec.meet k))

theorem localPoint_pull (x : Test X S) (f : T ⟶ S) (h : C.sieve x f) (g : U ⟶ T) :
    (a.localPoint x f h).pull g =
      a.localPoint x (g ≫ f) ((C.sieve x).downward_closed h g) := by
  apply Subtype.ext
  exact (Components.pull_oneAt (a.label h.choose) g).trans
    (a.localPoint_val _ _ _ (h.choose_spec.down g)).symm

theorem glue (h : C.Covers) (x : Test X S) :
    ∃! p : Fiber (value F x), ∀ {T : Site} (f : T ⟶ S) (i : C.I), C.Hit x f i →
      p.val.pull f = Components.oneAt T.unop (a.label i) := by
  obtain ⟨p,e,k⟩ := Fiber.glue (h x) (a.localPoint x) (a.localPoint_pull x)
  refine ⟨p,fun f i u => ?_,fun q hq => k q fun f hf => ?_⟩
  · exact (congrArg Subtype.val (e f ⟨i,u⟩)).trans (a.localPoint_val x f _ u)
  exact Subtype.ext (hq f hf.choose hf.choose_spec)

end Assignment
end Charts
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
