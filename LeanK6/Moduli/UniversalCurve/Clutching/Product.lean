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

public import LeanK6.Moduli.UniversalCurve.Clutching.Welding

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


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

def ProductZero (J : Join t s n a) (p : Data.Curve x) (q : Data.Curve y) : Prop :=
  ∃ (u : Data.Moving x) (v : Data.Moving y),
    point u = p ∧ point v = q ∧ Perpendicular J u v

theorem product_iff (p : Data.Moving x) (q : Data.Moving y) :
    ProductZero J (point p) (point q) ↔
      ∀ ⦃i j⦄, i ≠ j → ∀ ⦃u v⦄, u ≠ v →
        minor p (marked x (some (peg J))) i j * minor q (marked y none) u v = 0 := by
  rw [← perpendicular_iff]
  constructor
  · rintro ⟨b,c,l,r,e⟩
    exact e.congr (point_eq.mp l) (point_eq.mp r)
  · exact fun e => ⟨p,q,rfl,rfl,e⟩

theorem ProductZero.push {p : Data.Curve x} {q : Data.Curve y} (e : ProductZero J p q)
    (f : R →+* S) : ProductZero J (baseChange x f p) (baseChange y f q) := by
  obtain ⟨u,v,rfl,rfl,h⟩ := e
  refine ⟨u.push f,v.push f,rfl,rfl,?_⟩
  intro j d i l g
  simp only [Data.Moving.push,← map_mul,h d g,map_zero]

theorem over_domain [IsDomain R] (p : Data.Curve x) (q : Data.Curve y) :
    ProductZero J p q ↔ p = point (marked x (some (peg J))) ∨ q = point (marked y none) := by
  constructor
  · rintro ⟨u,v,rfl,rfl,e⟩
    exact (field_branches e).imp point_eq.mpr point_eq.mpr
  · rintro (rfl|rfl)
    · obtain ⟨v,rfl⟩ := Quotient.exists_rep q
      exact ⟨_,_,rfl,rfl,parent_left J x v⟩
    · obtain ⟨u,rfl⟩ := Quotient.exists_rep p
      exact ⟨_,_,rfl,rfl,parent_right J u y⟩

abbrev union (J : Join t s n a) (x : Data t R) (y : Data s R) :=
  {r : Data.Curve x × Data.Curve y // ProductZero J r.1 r.2}

namespace Weld

variable (w : Weld J x y z)

def resolve (p : Data.Curve z) : union J x y :=
  ⟨(w.select_left.contract p,w.select_right.contract p),by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep p
    exact ⟨_,_,rfl,rfl,projected w u⟩⟩

theorem bijective : Function.Bijective w.resolve := by
  constructor
  · intro p q h
    exact w.recover (congrArg (fun c => c.val.1) h) (congrArg (fun c => c.val.2) h)
  · rintro ⟨⟨p,q⟩,e⟩
    change ProductZero J p q at e
    obtain ⟨u,v,rfl,rfl,h⟩ := e
    exact ⟨point (combine w h),Subtype.ext (Prod.ext
      (point_eq.mpr (left_inverse w h)) (point_eq.mpr (right_inverse w h)))⟩

def pairing : Data.Curve z ≃ union J x y := Equiv.ofBijective _ w.bijective

theorem pairing_natural (f : R →+* S) (p : Data.Curve z) :
    ((w.push f).pairing (baseChange z f p)).val =
      (baseChange x f (w.pairing p).val.1,baseChange y f (w.pairing p).val.2) := by
  obtain ⟨_,rfl⟩ := Quotient.exists_rep p
  rfl

theorem exists_unique (p : Data.Curve x) (q : Data.Curve y) :
    (∃! u : Data.Curve z, w.select_left.contract u = p ∧ w.select_right.contract u = q) ↔
      ProductZero J p q := by
  constructor
  · rintro ⟨u,⟨rfl,rfl⟩,_⟩
    exact (w.resolve u).property
  intro h
  obtain ⟨u,e⟩ := w.bijective.2 ⟨(p,q),h⟩
  have g := congrArg (fun c => c.val.1) e
  have l := congrArg (fun c => c.val.2) e
  exact ⟨u,⟨g,l⟩,fun b t => w.recover (t.1.trans g.symm) (t.2.trans l.symm)⟩

end Weld

def chart_pairing [Algebra ℂ R] (h : Grafted J C D G) (u : Coarse C R) (v : Coarse D R) :
    Data.Curve (Data.coordinates (Sew.weld h u v)) ≃
      union J (Data.coordinates u) (Data.coordinates v) := (from_chart h u v).pairing

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
