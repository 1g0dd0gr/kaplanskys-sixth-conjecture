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

public import LeanK6.Moduli.UniversalCurve.Representability.Detect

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

variable {R B : Type} [CommRing R] [CommRing B] {a : Data m R} {A : Distance m} {i j : Fin m}

theorem reach_push (h : a.reaches A i) (f : R →+* B) : (a.push f).reaches A i :=
  Data.reads ((Data.Reads.push h f).unit)

theorem input_push (h : Input a i A) (f : R →+* B) : Input (a.push f) i A :=
  ⟨reach_push h.finite f,fun _ e =>
    ⟨reach_push (h.minimal e).1 f,reach_push (h.minimal e).2 f⟩⟩

theorem output_push (h : Output a A) (f : R →+* B) : Output (a.push f) A :=
  fun u => reach_push (h u) f

theorem rate_push (h : Input a i A) (f : R →+* B) (g : i ≠ j) :
    rate (a.push f) i A j = f (rate a i A j) := by
  unfold rate
  rw [map_sub]
  exact congrArg₂ (· - ·) ((Data.Reads.push (h.minimal g).2 f).read_eq)
    ((Data.Reads.push (h.minimal g).1 f).read_eq)

def InputOpen (a : Data m R) (i : Fin m) (A : Distance m) (x : R) : Prop :=
  ∀ ⦃j⦄, i ≠ j → IsUnit (1 - rate a i A j * x)

def OutputOpen (a : Data m R) (A : Distance m) (x : R) : Prop :=
  ∀ j, IsUnit (1 - a.read A.a j A.b * x)

theorem InputOpen.push {x : R} (e : InputOpen a i A x) (h : Input a i A) (f : R →+* B) :
    InputOpen (a.push f) i A (f x) := by
  intro j g
  rw [rate_push h f g,← map_mul,← map_one f,← map_sub]
  exact (e g).map f

theorem OutputOpen.push {x : R} (e : OutputOpen a A x) (h : Output a A) (f : R →+* B) :
    OutputOpen (a.push f) A (f x) := by
  intro j
  rw [(Data.Reads.push (h j) f).read_eq,← map_mul,← map_one f,← map_sub]
  exact (e j).map f

variable {d : Data m S.unop} {p q : AffineFiber (S:=S) d} {x : S.unop}

theorem local_points (p q : AffineFiber (S:=S) d)
    (e : ∀ {T : Site} (f : T ⟶ S) (u v : Data.Moving (imageOf d f)),
      transport f p = embed (S:=T) (imageOf d f) (Data.Moving.point u) →
      transport f q = embed (S:=T) (imageOf d f) (Data.Moving.point v) → u.Same v) : p = q := by
  apply unique (etaleTopology.intersection_covering (available_cover p) (available_cover q))
  intro T f h
  have a := display p f h.1
  have b := display q f h.2
  obtain ⟨u,hu⟩ := Quotient.exists_rep (present p f h.1)
  obtain ⟨v,hv⟩ := Quotient.exists_rep (present q f h.2)
  rw [← hu] at a
  rw [← hv] at b
  exact a.trans ((congrArg _ (point_eq.mpr (e _ u v a b))).trans b.symm)

theorem input_unique (h : Input d i A) (e : InputOpen d i A x)
    (hp : FiniteAt p A (d.read A.a i A.b + x)) (hq : FiniteAt q A (d.read A.a i A.b + x)) :
    p = q := by
  apply local_points
  intro T f u v l r
  let g := f.unop.hom.toRingHom
  have a := hp f _ l
  have b := hq f _ r
  rw [PLine.map_affine,map_add,← (Data.Reads.push h.finite g).read_eq] at a b
  exact ((input_push h g).unique ((Components.eval_finite u _ _).mp a)
    (e.push h g)).trans ((input_push h g).unique ((Components.eval_finite v _ _).mp b)
      (e.push h g)).symm

theorem output_unique (h : Output d A) (e : OutputOpen d A x)
    (hp : NorthAt p A x) (hq : NorthAt q A x) : p = q := by
  apply local_points
  intro T f u v l r
  let g := f.unop.hom.toRingHom
  have a := hp f _ l
  have b := hq f _ r
  rw [reciprocal_map] at a b
  exact ((output_push h g).unique ((Components.eval_reciprocal u _ _).mp a)
    (e.push h g)).trans ((output_push h g).unique ((Components.eval_reciprocal v _ _).mp b)
      (e.push h g)).symm

theorem at_input (h : Input d i A) (e : InputOpen d i A x) :
    ∃! p : AffineFiber (S:=S) d, FiniteAt p A (d.read A.a i A.b + x) := by
  have l : FiniteAt (embed (S:=S) d (Data.Moving.point (h.translate x e).point)) A (d.read A.a i A.b + x) :=
    (finite_embed (S:=S) A (h.translate x e).point _).mpr (h.translate_at x e)
  exact ⟨_,l,fun _ a => input_unique h e a l⟩

theorem at_output (h : Output d A) (e : OutputOpen d A x) :
    ∃! p : AffineFiber (S:=S) d, NorthAt p A x := by
  have l : NorthAt (embed (S:=S) d (Data.Moving.point (h.translate x e))) A x :=
    (north_embed (S:=S) A (h.translate x e) _).mpr (h.translate_at x e)
  exact ⟨_,l,fun _ a => output_unique h e a l⟩

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
