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

public import LeanK6.Moduli.Stacks.Presentations.Groupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open MvPolynomial

structure ArrowTable (A D Z : Presentation) (W : Affine) (p : Regular W (A.U.prod D.U)) where
  pol : Z.R.I → MvPolynomial ((W.I ⊕ W.I) ⊕ A.R.I ⊕ D.R.I) ℂ
  lands : ∀ (K : Type) [CommRing K] [Algebra ℂ K] (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K),
    Affine.pair (A.s.app a) (D.s.app d) = p.app u →
    Affine.pair (A.t.app a) (D.t.app d) = p.app v →
    (fun j => aeval (Sum.elim (Sum.elim u.val v.val) (Sum.elim a.val d.val)) (pol j)) ∈
      Z.R.locus K

namespace ArrowTable

variable {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
  {K : Type} [CommRing K] [Algebra ℂ K]

def app (r : ArrowTable A D Z W p) (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v) : Z.R.Pt K :=
  ⟨_,r.lands K u v a d h k⟩

theorem source_unit (x : (A.U.prod D.U).Pt K) :
    Affine.pair (A.s.app (A.e.app (Affine.left x))) (D.s.app (D.e.app (Affine.right x))) = x := by
  rw [(A.laws K).se,(D.laws K).se,Affine.pair_proj]

theorem target_unit (x : (A.U.prod D.U).Pt K) :
    Affine.pair (A.t.app (A.e.app (Affine.left x))) (D.t.app (D.e.app (Affine.right x))) = x := by
  rw [(A.laws K).te,(D.laws K).te,Affine.pair_proj]

theorem source_mul {u : W.Pt K} {a b : A.R.Pt K} {d e : D.R.Pt K}
    (ha : A.t.app a = A.s.app b) (hd : D.t.app d = D.s.app e)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u) :
    Affine.pair (A.s.app (A.mul a b ha)) (D.s.app (D.mul d e hd)) = p.app u := by
  rw [(A.laws K).sm,(D.laws K).sm,h]

theorem target_mul {v : W.Pt K} {a b : A.R.Pt K} {d e : D.R.Pt K}
    (ha : A.t.app a = A.s.app b) (hd : D.t.app d = D.s.app e)
    (h : Affine.pair (A.t.app b) (D.t.app e) = p.app v) :
    Affine.pair (A.t.app (A.mul a b ha)) (D.t.app (D.mul d e hd)) = p.app v := by
  rw [(A.laws K).tm,(D.laws K).tm,h]

end ArrowTable

structure FunctorLaws {A D Z : Presentation} {W : Affine} {p : Regular W (A.U.prod D.U)}
    (z : Regular W Z.U) (r : ArrowTable A D Z W p) (K : Type) [CommRing K] [Algebra ℂ K] :
    Prop where
  source : ∀ (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K) h k,
    Z.s.app (r.app u v a d h k) = z.app u
  target : ∀ (u v : W.Pt K) (a : A.R.Pt K) (d : D.R.Pt K) h k,
    Z.t.app (r.app u v a d h k) = z.app v
  unit : ∀ (u : W.Pt K),
    r.app u u (A.e.app (Affine.left (p.app u))) (D.e.app (Affine.right (p.app u)))
      (ArrowTable.source_unit (A:=A) (D:=D) _) (ArrowTable.target_unit (A:=A) (D:=D) _) =
      Z.e.app (z.app u)
  comp : ∀ (u v w : W.Pt K) (a b : A.R.Pt K) (d e : D.R.Pt K)
    (ha : A.t.app a = A.s.app b) (hd : D.t.app d = D.s.app e)
    (h : Affine.pair (A.s.app a) (D.s.app d) = p.app u)
    (k : Affine.pair (A.t.app a) (D.t.app d) = p.app v)
    (l : Affine.pair (A.s.app b) (D.s.app e) = p.app v)
    (m : Affine.pair (A.t.app b) (D.t.app e) = p.app w),
    r.app u w (A.mul a b ha) (D.mul d e hd)
      (ArrowTable.source_mul ha hd h) (ArrowTable.target_mul ha hd m) =
      Z.mul (r.app u v a d h k) (r.app v w b e l m)
        ((target u v a d h k).trans (source v w b e l m).symm)

structure Morphism (A D Z : Presentation) where
  W : Affine
  hW : Smooth W (A.dim+D.dim)
  p : Regular W (A.U.prod D.U)
  hp : Etale p
  cover : Function.Surjective p.map
  z : Regular W Z.U
  r : ArrowTable A D Z W p
  laws : ∀ (K : Type) [CommRing K] [Algebra ℂ K], FunctorLaws z r K

end LeanK6.Divisibility.Algebraic
end
