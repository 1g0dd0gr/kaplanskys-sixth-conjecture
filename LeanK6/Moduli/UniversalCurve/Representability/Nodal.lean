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

public import LeanK6.Moduli.UniversalCurve.Representability.Smooth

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

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

open Data.Moving

variable {R B : Type} [CommRing R] [CommRing B] {a : Data m R}

def Around (C : Seam a) (x y : R) : Prop :=
  (∀ ⦃b⦄, b ∉ C.side → IsUnit (1 - C.invHigh b * x)) ∧
  (∀ ⦃b⦄, b ∈ C.side → IsUnit (1 - C.low b * y))

theorem Around.push {C : Seam a} {x y : R} (h : Around C x y) (f : R →+* B) :
    Around (C.pull f) (f x) (f y) := by
  constructor
  · intro b g
    rw [show (C.pull f).invHigh b = f (C.invHigh b) from ((C.upper g).push f).read_eq,
      ← map_mul,← map_one f,← map_sub]
    exact (h.1 g).map f
  · intro b g
    rw [show (C.pull f).low b = f (C.low b) from ((C.lower g).push f).read_eq,
      ← map_mul,← map_one f,← map_sub]
    exact (h.2 g).map f

variable {d : Data m S.unop} {C : Seam d} {p q : AffineFiber (S:=S) d} {x y : S.unop}

def NodeAt (p : AffineFiber (S:=S) d) (C : Seam d) (x y : S.unop) : Prop :=
  FiniteAt p C.top x ∧ NorthAt p C.bottom y

theorem NodeAt.restrict (h : NodeAt p C x y) (f : T ⟶ S) :
    NodeAt (transport f p) (C.pull f.unop.hom.toRingHom) (f.unop.hom x) (f.unop.hom y) :=
  ⟨FiniteAt.restrict h.1 f,NorthAt.restrict h.2 f⟩

theorem node_embed (C : Seam d) (p : Data.Moving d) (x y : S.unop) :
    NodeAt (embed (S:=S) d (Data.Moving.point p)) C x y ↔
      p.AffineAt C.i C.k x ∧ p.ReciprocalAt C.i C.j y :=
  and_congr (finite_embed C.top p x) (north_embed C.bottom p y)

theorem NodeAt.equation (h : NodeAt p C x y) : x * y = C.t := by
  apply Frame.Transport.unique_scalar (available_cover p)
  intro T f hf
  have e := h.restrict f
  have a := display p f hf
  obtain ⟨u,hu⟩ := Quotient.exists_rep (present p f hf)
  rw [a,← hu] at e
  have b := (node_embed _ u _ _).mp e
  rw [map_mul]
  exact (((C.pull f.unop.hom.toRingHom).equation b.1 b.2).trans (C.pull_t _))

theorem node_unique (l : Around C x y) (h : NodeAt p C x y) (g : NodeAt q C x y) : p = q := by
  apply local_points
  intro T f u v r s
  have a := h.restrict f
  have b := g.restrict f
  rw [r] at a
  rw [s] at b
  have d := (node_embed _ u _ _).mp a
  have e := (node_embed _ v _ _).mp b
  let k := f.unop.hom.toRingHom
  let t : (C.pull k).Chart :=
    ⟨_,_,(C.pull k).equation d.1 d.2,(l.push k).2,(l.push k).1⟩
  exact (t.determines d.1 d.2).trans (t.determines e.1 e.2).symm

theorem at_node (l : Around C x y) :
    (∃! p : AffineFiber (S:=S) d, NodeAt p C x y) ↔ x * y = C.t := by
  constructor
  · rintro ⟨p,h,_⟩
    exact h.equation
  intro e
  let t : C.Chart := ⟨x,y,e,l.2,l.1⟩
  have h := (node_embed (S:=S) C t.point x y).mpr ⟨t.high,t.low⟩
  exact ⟨_,h,fun _ g => node_unique l g h⟩

def IsParameter (C : Seam d) (t : S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (x y : T.unop), Around (C.pull f.unop.hom.toRingHom) x y →
    ((∃! p : AffineFiber (S:=T) (imageOf d f), NodeAt p (C.pull f.unop.hom.toRingHom) x y) ↔
      x * y = f.unop.hom t)

theorem parameter_spec (C : Seam d) : IsParameter (S:=S) C C.smoothing := by
  intro T f x y l
  rw [at_node l,Seam.pull_t,Seam.smoothing_eq]
  rfl

theorem unique_parameter (C : Seam d) : ∃! t, IsParameter (S:=S) C t := by
  refine ⟨C.smoothing,parameter_spec C,?_⟩
  intro t h
  obtain ⟨B,_,g,x,y,inj,e,hx,hy⟩ := Seam.generic_pair C.t
  let := (g.comp (algebraMap ℂ S.unop)).toAlgebra
  let l : S.unop →ₐ[ℂ] B := { __ := g, commutes' _ := rfl }
  let f : spec B ⟶ S := (CommAlgCat.ofHom l).op
  have a : Around (C.pull g) x y := by
    constructor
    · intro i hi
      rw [show (C.pull g).invHigh i = g (C.invHigh i) from ((C.upper hi).push g).read_eq]
      exact hx _
    · intro i hi
      rw [show (C.pull g).low i = g (C.low i) from ((C.lower hi).push g).read_eq]
      exact hy _
  have k : x * y = (C.pull g).t := e.trans (C.pull_t g).symm
  have eq := (h f x y a).mp ((at_node (S:=spec B) a).mpr k)
  rw [Seam.smoothing_eq]
  exact inj (eq.symm.trans e)

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
