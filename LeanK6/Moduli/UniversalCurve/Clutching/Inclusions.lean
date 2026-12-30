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

public import LeanK6.Moduli.UniversalCurve.Clutching.Product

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

def leftPair (J : Join t s n a) (y : Data s R) (p : Data.Curve x) : union J x y :=
  ⟨(p,point (marked y none)),by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep p
    exact ⟨u,_,rfl,rfl,parent_right J u y⟩⟩

def rightPair (J : Join t s n a) (x : Data t R) (q : Data.Curve y) : union J x y :=
  ⟨(point (marked x (some (peg J))),q),by
    obtain ⟨v,rfl⟩ := Quotient.exists_rep q
    exact ⟨_,v,rfl,rfl,parent_left J x v⟩⟩

namespace Weld
variable (w : Weld J x y z)

def left : Data.Curve x ↪ Data.Curve z :=
  ⟨fun p => w.pairing.symm (leftPair J y p),by
    intro p q e
    exact congrArg (fun c => c.val.1) (w.pairing.symm.injective e)⟩

def right : Data.Curve y ↪ Data.Curve z :=
  ⟨fun p => w.pairing.symm (rightPair J x p),by
    intro p q e
    exact congrArg (fun c => c.val.2) (w.pairing.symm.injective e)⟩

theorem split_left (p : Data.Curve x) :
    w.select_left.contract (w.left p) = p ∧
      w.select_right.contract (w.left p) = point (marked y none) :=
  have h := w.pairing.apply_symm_apply (leftPair J y p)
  ⟨congrArg (fun c => c.val.1) h,congrArg (fun c => c.val.2) h⟩

theorem split_right (q : Data.Curve y) :
    w.select_left.contract (w.right q) = point (marked x (some (peg J))) ∧
      w.select_right.contract (w.right q) = q :=
  have h := w.pairing.apply_symm_apply (rightPair J x q)
  ⟨congrArg (fun c => c.val.1) h,congrArg (fun c => c.val.2) h⟩

theorem meet (p : Data.Curve x) (q : Data.Curve y) :
    w.left p = w.right q ↔ p = point (marked x (some (peg J))) ∧ q = point (marked y none) := by
  constructor
  · intro e
    have h := w.split_left p
    rw [e] at h
    exact ⟨h.1.symm.trans (w.split_right q).1,(w.split_right q).2.symm.trans h.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def node := w.right (point (marked y none))

theorem node_eq : w.node = w.left (point (marked x (some (peg J)))) := rfl

theorem union_over_domain [IsDomain R] (b : Data.Curve z) :
    (∃ p, b = w.left p) ∨ (∃ q, b = w.right q) := by
  have h : ProductZero J (w.select_left.contract b) (w.select_right.contract b) :=
    (w.resolve b).property
  rcases (over_domain _ _).mp h with l|r
  · exact .inr ⟨_,w.recover (l.trans (w.split_right _).1.symm) (w.split_right _).2.symm⟩
  · exact .inl ⟨_,w.recover (w.split_left _).1.symm (r.trans (w.split_left _).2.symm)⟩

theorem left_mark (k : Fin n) :
    w.select_left.contract (point (marked z (some k))) =
      point (marked x (some (J.out k))) := by
  apply point_eq.mpr
  intro u v e
  have h := w.outside ((outMap J).injective.ne e) (not_both J e) k
  rw [out_choice,out_choice] at h
  exact h

theorem right_mark (h : k ∈ run n a s) :
    w.select_right.contract (point (marked z (some k))) =
      point (marked y (some (J.into k))) := by
  apply point_eq.mpr
  intro u v e
  have l := w.inside ((inMap J).injective.ne e) (inMap_mem J _) (inMap_mem J _) h
  rw [in_choice,in_choice] at l
  exact l

theorem right_out (h : k ∉ run n a s) :
    w.select_right.contract (point (marked z (some k))) = point (marked y none) := by
  apply point_eq.mpr
  intro u v e
  have l := w.pole ((inMap J).injective.ne e) (inMap_mem J _) (inMap_mem J _) h
  exact (mul_zero _).trans ((one_mul _).trans l).symm

theorem inner_mark (h : k ∈ run n a s) :
    point (marked z (some k)) = w.right (point (marked y (some (J.into k)))) := by
  have t := w.left_mark k
  rw [show J.out k = peg J from (out_eq J _).mpr h] at t
  exact w.recover (t.trans (w.split_right _).1.symm) ((w.right_mark h).trans (w.split_right _).2.symm)

theorem outer_mark (h : k ∉ run n a s) :
    point (marked z (some k)) = w.left (point (marked x (some (J.out k)))) :=
  w.recover ((w.left_mark k).trans (w.split_left _).1.symm)
    ((w.right_out h).trans (w.split_left _).2.symm)

theorem output_mark : point (marked z none) = w.left (point (marked x none)) :=
  w.recover (w.split_left _).1.symm (w.split_left _).2.symm

end Weld

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
