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

public import LeanK6.Moduli.Stacks.Presentations.Product
public import LeanK6.Moduli.Stacks.Properness.AlgebraicProper
public import LeanK6.Moduli.Stacks.EtaleCharts.Criteria

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {K : Type} [CommRing K] [Algebra ℂ K]

structure Operations where
  U : Affine
  R : Affine
  s : Regular R U
  t : Regular R U
  e : Regular U R
  i : Regular R R
  product : R.I → MvPolynomial (R.I ⊕ R.I) ℂ
  lands : ∀ (L : Type) [CommRing L] [Algebra ℂ L] (a b : R.Pt L),
    t.app a = s.app b → (fun j => aeval (Sum.elim a.val b.val) (product j)) ∈ R.locus L

def Operations.mul (X : Operations) (a b : X.R.Pt K) (d : X.t.app a = X.s.app b) : X.R.Pt K :=
  ⟨_,X.lands K a b d⟩

structure GroupoidLaws (X : Operations) (K : Type) [CommRing K] [Algebra ℂ K] : Prop where
  se : ∀ x : X.U.Pt K, X.s.app (X.e.app x) = x
  te : ∀ x : X.U.Pt K, X.t.app (X.e.app x) = x
  si : ∀ a : X.R.Pt K, X.s.app (X.i.app a) = X.t.app a
  ti : ∀ a : X.R.Pt K, X.t.app (X.i.app a) = X.s.app a
  sm : ∀ (a b : X.R.Pt K) h, X.s.app (X.mul a b h) = X.s.app a
  tm : ∀ (a b : X.R.Pt K) h, X.t.app (X.mul a b h) = X.t.app b
  left : ∀ a : X.R.Pt K, X.mul (X.e.app (X.s.app a)) a (te _) = a
  right : ∀ a : X.R.Pt K, X.mul a (X.e.app (X.t.app a)) (se _).symm = a
  left_inv : ∀ a : X.R.Pt K, X.mul (X.i.app a) a (ti a) = X.e.app (X.t.app a)
  right_inv : ∀ a : X.R.Pt K, X.mul a (X.i.app a) (si a).symm = X.e.app (X.s.app a)
  assoc : ∀ (a b c : X.R.Pt K) h k,
    X.mul (X.mul a b h) c ((tm a b h).trans k) =
      X.mul a (X.mul b c k) (h.trans (sm b c k).symm)

structure Presentation extends Operations where
  laws : ∀ (L : Type) [CommRing L] [Algebra ℂ L], GroupoidLaws toOperations L
  dim : ℕ
  objects : Smooth U dim
  arrows : Smooth R dim
  source : Etale s
  target : Etale t
  diagonal : FiniteDiagonal s t
  proper : ProperByValuations s t

namespace Presentation

variable (X : Presentation)

abbrev rule := X.laws ℂ

abbrev identity := X.e.map
abbrev reverse := X.i.map

def transport (a b : X.R.C) (h : X.t.map a = X.s.map b) : X.R.C :=
  X.toOperations.mul a b h

theorem transport_eq (a b : X.R.C) (h : X.t.map a = X.s.map b) (j : X.R.I) :
    (X.transport a b h).val j = aeval (Sum.elim a.val b.val) (X.product j) := rfl

theorem start (a b : X.R.C) (h : X.t.map a = X.s.map b) :
    X.s.map (X.transport a b h) = X.s.map a := X.rule.sm a b h

theorem stop (a b : X.R.C) (h : X.t.map a = X.s.map b) :
    X.t.map (X.transport a b h) = X.t.map b := X.rule.tm a b h

end Presentation

end LeanK6.Divisibility.Algebraic
end
