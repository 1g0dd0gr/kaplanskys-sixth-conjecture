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

public import LeanK6.Moduli.RootStacks.Equations.Expansion
public import LeanK6.Moduli.MarkedSpheres.RootCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

def lengths (s : T.Free → R) (b : T.Node → R) (V : T.Node) : R := b V * width s V

def denominator (s : T.Free → R) (b : T.Node → R) : R := discriminant s (lengths s b)

theorem lengths_map (f : R →+* S) (s : T.Free → R) (b : T.Node → R) :
    f ∘ lengths s b = lengths (f ∘ s) (f ∘ b) := by
  funext V
  rw [Function.comp_apply,lengths,map_mul,width_map]; rfl

theorem denominator_map (f : R →+* S) (s : T.Free → R) (b : T.Node → R) :
    f (denominator s b) = denominator (f ∘ s) (f ∘ b) := by
  rw [denominator,discriminant_map,lengths_map]; rfl

structure Coarse (T : Tree m) (R : Type) [CommRing R] where
  shape : T.Free → R
  normal : T.Node → R
  admissible : IsUnit (denominator shape normal)

namespace Coarse

@[ext] theorem ext {q p : Coarse T R} (hs : q.shape = p.shape) (hn : q.normal = p.normal) :
    q = p := by cases q; cases p; congr

def push (f : R →+* S) (q : Coarse T R) : Coarse T S where
  shape := f ∘ q.shape
  normal := f ∘ q.normal
  admissible := by rw [← denominator_map]; exact q.admissible.map f

def sectionAt (q : Coarse T R) (k : Index m) : R :=
  k.elim (fun _ => 0) fun D => if h : D.val ∈ T.vertices then q.normal (D.strand h) else 1

theorem section_node (q : Coarse T R) (V : T.Node) :
    q.sectionAt (.inr (Tree.cut V)) = q.normal V := by
  change (if h : V.val.val ∈ T.vertices then q.normal _ else 1) = _
  rw [dite_eq_left V.val.property]
  rfl

theorem section_outside (q : Coarse T R) (D : Cut m) (h : D.val ∉ T.vertices) :
    q.sectionAt (.inr D) = 1 := by
  simp only [sectionAt,Sum.elim_inr,dite_eq_right h]

theorem section_push (f : R →+* S) (q : Coarse T R) (k : Index m) :
    (push f q).sectionAt k = f (q.sectionAt k) := by
  rcases k with _|D
  · exact (map_zero f).symm
  simp only [sectionAt,Sum.elim_inr]
  split
  · rfl
  · exact (map_one f).symm

end Coarse

structure Frame (T : Tree m) (r : ℕ) (R : Type) [CommRing R] where
  base : Coarse T R
  coeff : Index m → Rˣ
  sectionVal : Index m → R
  power : ∀ k, (coeff k : R) * sectionVal k ^ r = base.sectionAt k
  mark : ∀ i, sectionVal (.inl i) = 0

namespace Frame

@[ext] theorem ext {x y : Frame T r R} (hb : x.base = y.base) (hc : x.coeff = y.coeff)
    (hs : x.sectionVal = y.sectionVal) : x = y := by cases x; cases y; congr

def push (f : R →+* S) (x : Frame T r R) : Frame T r S where
  base := x.base.push f
  coeff k := Units.map f.toMonoidHom (x.coeff k)
  sectionVal := f ∘ x.sectionVal
  power k := by rw [Coarse.section_push,← x.power,map_mul,map_pow]; rfl
  mark i := by rw [Function.comp_apply,x.mark,map_zero]

theorem normal_eq (x : Frame T r R) (V : T.Node) :
    x.base.normal V =
      (x.coeff (.inr (Tree.cut V)) : R) * x.sectionVal (.inr (Tree.cut V)) ^ r :=
  (x.base.section_node V).symm.trans (x.power _).symm

theorem off_eq (x : Frame T r R) (D : Cut m) (h : D.val ∉ T.vertices) :
    (x.coeff (.inr D) : R) * x.sectionVal (.inr D) ^ r = 1 :=
  (x.power _).trans (x.base.section_outside _ h)

theorem off_unit [NeZero r] (x : Frame T r R) (D : Cut m) (h : D.val ∉ T.vertices) :
    IsUnit (x.sectionVal (.inr D)) :=
  (isUnit_pow_iff (NeZero.ne r)).mp (IsUnit.of_mul_eq_one_right _ (x.off_eq D h))

end Frame

end LeanK6.Divisibility.RootAlgebra
end
