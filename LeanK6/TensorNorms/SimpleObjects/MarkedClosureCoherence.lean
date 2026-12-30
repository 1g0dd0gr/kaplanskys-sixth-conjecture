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
public import LeanK6.TensorNorms.SimpleObjects.MarkedClosureNatural
public import LeanK6.TensorNorms.SimpleObjects.MarkedAtomicAssociator
public import LeanK6.TensorNorms.SimpleObjects.MarkedBraidInverses

@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape

open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust

variable {S K : Type} [Fintype S] [DecidableEq S] [Field K]

structure Coherent (D : Shape S) (F : Rules S) (y : D.Entry F → K) : Prop where
  involution : Function.Involutive D.dual
  natural : D.Natural F y
  pentagon : ∀ (a b c d : W S) e,
    (pentagonShort D F a b c d).coeff y e = (pentagonLong D F a b c d).coeff y e
  triangle : ∀ (a b : W S) e,
    ((forward D F a .unit b).comp ((leftOut D F b).right a)).coeff y e =
      ((rightOut D F a).left b).coeff y e
  hexagon_right : ∀ (a b c : W S) e,
    (hexRightBlock D F a b c).coeff y e = (hexRightSteps D F a b c).coeff y e
  hexagon_left : ∀ (a b c : W S) e,
    (hexLeftBlock D F a b c).coeff y e = (hexLeftSteps D F a b c).coeff y e
  left_unit : ∀ (a : W S) e,
    ((leftOut D F a).comp (leftIn D F a)).coeff y e = 1 ∧
    ((leftIn D F a).comp (leftOut D F a)).coeff y e = 1
  right_unit : ∀ (a : W S) e,
    ((rightOut D F a).comp (rightIn D F a)).coeff y e = 1 ∧
    ((rightIn D F a).comp (rightOut D F a)).coeff y e = 1
  assoc : ∀ (a b c : W S) e,
    ((forward D F a b c).comp (backward D F a b c)).coeff y e = 1 ∧
    ((backward D F a b c).comp (forward D F a b c)).coeff y e = 1
  braid : ∀ (a b : W S) e,
    ((WordRoute.braid D F a b).comp (unbraid D F a b)).coeff y e = 1 ∧
    ((unbraid D F a b).comp (WordRoute.braid D F a b)).coeff y e = 1
  left_dual : ∀ (u : W S) e,
    (zig (cupLeft D F u) (capLeft D F u)).coeff y e = 1 ∧
    (zag (cupLeft D F u) (capLeft D F u)).coeff y e = 1
  right_dual : ∀ (u : W S) e,
    (zig (cup D F u) (cap D F u)).coeff y e = 1 ∧
    (zag (cup D F u) (cap D F u)).coeff y e = 1
  assoc_channels : F.LeftInverse (D.assoc F y) ∧ ∀ a b c e,
    (D.assoc F y).m a b c e * (D.assoc F y).inv a b c e = 1
  braid_channels : ∀ a b e, D.uncrossing F y a b e * D.crossing F y a b e = 1 ∧
    D.crossing F y a b e * D.uncrossing F y a b e = 1

end LeanK6.Structure.Shape

namespace LeanK6.Simple.Data

open LeanK6.Power.Half LeanK6.GroundField Matrix Module
open LeanK6.Exhaust LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Closure

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]

theorem closure_coherent (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    T.shape.Coherent T.rules y where
  involution := T.star_star
  natural := T.closure_natural y hy
  pentagon a b c d := T.closure_pentagon a b c d y hy
  triangle a b := T.closure_unitTriangle a b y hy
  hexagon_right a b c := T.closure_right_hexagon a b c y hy
  hexagon_left a b c := T.closure_left_hexagon a b c y hy
  left_unit a := T.closure_leftUnit_inverses a y hy
  right_unit a := T.closure_rightUnit_inverses a y hy
  assoc a b c := T.closure_assoc_inverses a b c y hy
  braid := braid_inverse_word T.shape T.rules y (T.closure_braid_inverses y hy)
  left_dual u := T.closure_duality_left u y hy
  right_dual u := T.closure_duality_right u y hy
  assoc_channels := T.closure_native_assoc_inverse y hy
  braid_channels := T.closure_braid_inverses y hy

end LeanK6.Simple.Data

namespace LeanK6.Tree.WordRoute
open LeanK6.Rigidity LeanK6.Structure LeanK6.Exhaust

attribute [local implicit_reducible] copies Copies.product

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {u v : W S} (R : WordRoute (K := K) D F u v) {y : D.Entry F → K}

theorem left_zero (h : ∀ e, R.coeff y e = 0) (w : W S) (e : S) : (R.left w).coeff y e = 0 := by
  ext j ⟨a,b,ia,ib,r⟩
  simp [left,leftCoeff,emit,h]

theorem right_zero (h : ∀ e, R.coeff y e = 0) (w : W S) (e : S) : (R.right w).coeff y e = 0 := by
  ext j ⟨a,b,ia,ib,r⟩
  simp [right,rightCoeff,emit,h]

theorem atom_ne (D : Shape S) (F : Rules S) (a : S) :
    (0 : Matrix (WordIx D F (.atom a) a) (WordIx D F (.atom a) a) K) ≠ 1 := by
  let i : WordIx D F (.atom a) a := ⟨rfl⟩
  exact fun h => zero_ne_one (α := K) (by simpa using congrArg (fun M => M i i) h)

end LeanK6.Tree.WordRoute
end
