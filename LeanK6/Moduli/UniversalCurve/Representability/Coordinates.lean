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

public import LeanK6.Moduli.UniversalCurve.Representability.Relative
public import LeanK6.Moduli.UniversalCurve.Representability.AtBranch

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

open Components
variable {d : Data m S.unop} (p : AffineFiber (S:=S) d) (A : Distance m)

def Has (z : PLine S.unop) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (u : Data.Curve (imageOf d f)),
    transport f p = embed (S:=T) (imageOf d f) u →
    eval A.ne u = PLine.map f.unop.hom.toRingHom z

abbrev FiniteAt (x : S.unop) : Prop := Has p A (PLine.affine x)
abbrev NorthAt (x : S.unop) : Prop := Has p A (reciprocal x)

theorem has_embed (u : Data.Curve d) (z : PLine S.unop) :
    Has (embed (S:=S) d u) A z ↔ eval A.ne u = z := by
  constructor
  · intro h
    have e := h (𝟙 S) u (transport_id _)
    obtain ⟨v,rfl⟩ := Quotient.exists_rep z
    exact e
  · intro h T f b e
    have l := (embed (S:=T) _).injective ((transport_embed f _).symm.trans e)
    rw [← l,eval_map,h]

theorem finite_embed (u : Data.Moving d) (x : S.unop) :
    FiniteAt (embed (S:=S) d (Data.Moving.point u)) A x ↔ u.AffineAt A.a A.b x :=
  (has_embed _ _ _).trans (eval_finite _ _ _)

theorem north_embed (u : Data.Moving d) (x : S.unop) :
    NorthAt (embed (S:=S) d (Data.Moving.point u)) A x ↔ u.ReciprocalAt A.a A.b x :=
  (has_embed _ _ _).trans (eval_reciprocal _ _ _)

theorem reciprocal_map {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (a : R) :
    PLine.map f (reciprocal a) = reciprocal (f a) := by
  apply PLine.eq.mpr
  change f 1 * f a = 1 * f a
  rw [map_one]

theorem reciprocal_injective {R : Type} [CommRing R] :
    Function.Injective (reciprocal (R:=R)) := by
  intro x y e
  have h : 1 * y = 1 * x := PLine.eq.mp e
  rwa [one_mul,one_mul,eq_comm] at h

variable {p A} {z w : PLine S.unop} {x y : S.unop}

theorem Has.restrict (h : Has p A z) (f : T ⟶ S) :
    Has (transport f p) A (PLine.map f.unop.hom.toRingHom z) := by
  intro U g u e
  rw [h (g ≫ f) u ((transport_comp f g p).symm.trans e)]
  obtain ⟨_,rfl⟩ := Quotient.exists_rep z
  rfl

theorem Has.unique (h : Has p A z) (k : Has p A w) : z = w := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep z
  obtain ⟨b,rfl⟩ := Quotient.exists_rep w
  apply PLine.eq.mpr
  unfold Homogeneous.Agree
  apply Frame.Transport.unique_scalar (available_cover p)
  intro T f hf
  rw [map_mul,map_mul]
  exact PLine.eq.mp ((h _ _ (display p f hf)).symm.trans (k _ _ (display p f hf)))

theorem FiniteAt.unique (h : FiniteAt p A x) (k : FiniteAt p A y) : x = y :=
  PLine.affine_injective (Has.unique h k)

theorem NorthAt.unique (h : NorthAt p A x) (k : NorthAt p A y) : x = y :=
  reciprocal_injective (Has.unique h k)

theorem FiniteAt.restrict (h : FiniteAt p A x) (f : T ⟶ S) :
    FiniteAt (transport f p) A (f.unop.hom x) := by
  have a : Has (transport f p) A (PLine.map f.unop.hom.toRingHom (PLine.affine x)) := Has.restrict h f
  rwa [PLine.map_affine] at a

theorem NorthAt.restrict (h : NorthAt p A x) (f : T ⟶ S) :
    NorthAt (transport f p) A (f.unop.hom x) := by
  have a : Has (transport f p) A (PLine.map f.unop.hom.toRingHom (reciprocal x)) := Has.restrict h f
  rwa [reciprocal_map] at a

theorem ext {p q : AffineFiber (S:=S) d}
    (e : ∀ {T : Site} (f : T ⟶ S) (u v : Data.Curve (imageOf d f)),
      transport f p = embed (S:=T) (imageOf d f) u →
      transport f q = embed (S:=T) (imageOf d f) v →
      ∀ A : Distance m, eval A.ne u = eval A.ne v) : p = q := by
  apply unique (etaleTopology.intersection_covering (available_cover p) (available_cover q))
  intro T f hf
  rw [display p f hf.1,display q f hf.2]
  exact congrArg _ (Components.ext (fun {_ _} a =>
    e f _ _ (display p f hf.1) (display q f hf.2) ⟨_,_,a⟩))

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
