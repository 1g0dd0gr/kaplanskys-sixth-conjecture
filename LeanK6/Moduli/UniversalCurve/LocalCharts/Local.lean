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

public import LeanK6.Moduli.UniversalCurve.Fibers.Fiber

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

variable {d : Data m S.unop} {P Q : Sieve S}

abbrev AffineFiber {S : Site} (d : Data m S.unop) := Fiber (global (S:=S) d)

abbrev imageOf {S T : Site} (d : Data m S.unop) (f : T ⟶ S) := d.push f.unop.hom.toRingHom

def transport (f : T ⟶ S) (p : AffineFiber (S:=S) d) :
    AffineFiber (S:=T) (imageOf d f) := pullback f p

theorem transport_id (p : AffineFiber (S:=S) d) :
    transport (𝟙 S) p = p := Subtype.ext (restrict_id p.val)

theorem transport_comp (f : T ⟶ S) (g : U ⟶ T) (p : AffineFiber (S:=S) d) :
    transport g (transport f p) = transport (g ≫ f) p := Subtype.ext (restrict_comp f g p.val)

theorem transport_embed (f : T ⟶ S) (p : Data.Curve d) :
    transport f (embed (S:=S) d p) =
      embed (S:=T) (imageOf d f) (Data.Moving.baseChange d f.unop.hom.toRingHom p) :=
  embed_pull f p

theorem transport_marked (f : T ⟶ S) (l : Option (Fin m)) :
    transport f (point (global (S:=S) d) l) = point (global (S:=T) (imageOf d f)) l :=
  point_pull _ l f

theorem unique (h : P ∈ etaleTopology S) {x y : AffineFiber (S:=S) d}
    (e : ∀ {T : Site} (f : T ⟶ S), P f → transport f x = transport f y) : x = y := by
  apply Subtype.ext
  apply (oneMore m S).injective
  apply separated h
  intro T f hf
  rw [← oneMore_restrict,← oneMore_restrict]
  exact congrArg (fun u => oneMore m T u.val) (e f hf)

structure Local {S : Site} (d : Data m S.unop) (P : Sieve S) where
  app : ∀ {T : Site} (f : T ⟶ S), P f → Data.Curve (imageOf d f)
  change : ∀ {T U : Site} (f : T ⟶ S) (hf : P f) (g : U ⟶ T),
    Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom (app f hf) =
      app (g ≫ f) (P.downward_closed hf g)

namespace Local
variable (u : Local d P)

def motion (h : P ∈ etaleTopology S) : Motion m S where
  base := {
    domain := P
    cover := h
    data f _ := imageOf d f
    change _ _ _ := .refl _ }
  moving f hf := Quotient.out (u.app f hf)
  change f hf g := by
    have e := u.change f hf g
    have r := Quotient.out_eq (u.app f hf)
    have a := Quotient.out_eq (u.app (g ≫ f) (P.downward_closed hf g))
    exact Data.Moving.point_eq.mp
      ((congrArg (Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom) r).trans
        (e.trans a.symm))

def descend (h : P ∈ etaleTopology S) : AffineFiber (S:=S) d :=
  ⟨(u.motion h).value,(Family.eq_iff _ _).mpr fun _ _ _ => .refl _⟩

theorem restrict_descend (h : P ∈ etaleTopology S) (f : T ⟶ S) (hf : P f) :
    transport f (u.descend h) = embed (S:=T) (imageOf d f) (u.app f hf) := by
  apply Subtype.ext
  change restrict f (u.motion h).value = _
  rw [local_value (u.motion h) f hf]
  exact congrArg (fun p => (embed (S:=T) (imageOf d f) p).val)
    (Quotient.out_eq (u.app f hf))

end Local

def available (u : AffineFiber (S:=S) d) : Sieve S where
  arrows := fun {T} f => ∃ p : Data.Curve (imageOf d f), transport f u = embed (S:=T) (imageOf d f) p
  downward_closed := by
    rintro T U f ⟨p,e⟩ g
    exact ⟨_,(transport_comp f g u).symm.trans
      ((congrArg (transport g) e).trans (transport_embed g p))⟩

theorem available_cover (u : AffineFiber (S:=S) d) : available u ∈ etaleTopology S := by
  obtain ⟨P,h,g⟩ := locally_embedded u
  refine etaleTopology.superset_covering ?_ h
  intro T f hf
  obtain ⟨p,e,_⟩ := g f hf
  exact ⟨p,e.symm⟩

def present (u : AffineFiber (S:=S) d) (f : T ⟶ S) (h : available u f) :
    Data.Curve (imageOf d f) := h.choose

theorem display (u : AffineFiber (S:=S) d) (f : T ⟶ S) (h : available u f) :
    transport f u = embed (S:=T) (imageOf d f) (present u f h) := h.choose_spec

theorem present_change (u : AffineFiber (S:=S) d) (f : T ⟶ S) (h : available u f)
    (g : U ⟶ T) :
    Data.Moving.baseChange (imageOf d f) g.unop.hom.toRingHom (present u f h) =
      present u (g ≫ f) ((available u).downward_closed h g) := by
  apply (embed (S:=U) _).injective
  exact (transport_embed g _).symm.trans ((congrArg (transport g) (display u f h).symm).trans
    ((transport_comp _ _ _).trans (display _ _ _)))

def representatives (u : AffineFiber (S:=S) d) : Local d (available u) where
  app := present u
  change := present_change u

theorem reconstruct (u : AffineFiber (S:=S) d) :
    (representatives u).descend (available_cover u) = u := by
  apply unique (available_cover u)
  intro T f hf
  exact (Local.restrict_descend _ _ _ hf).trans (display u f hf).symm

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
