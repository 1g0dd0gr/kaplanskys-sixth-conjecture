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

public import LeanK6.Moduli.RootStacks.Equations.SewGlue
public import LeanK6.Moduli.RootStacks.Equations.Continuous
public import LeanK6.Moduli.Stacks.Presentations.Product

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Affine

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a) (C : Tree t) (D : Tree s) (r : ℕ) [NeZero r]

def natural : NaturalMap ((framed C r).prod (framed D r)) (framed (whole J C D) r) where
  app x := (framedPoints _ _ _).symm (glue J (framedPoints C r _ (left x)) (framedPoints D r _ (right x)))
  push_app f x := by
    apply (framedPoints _ _ _).injective
    rw [framed_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply,glue_push,
      ← framed_natural,← framed_natural]
    rfl

def clutching : Regular ((framed C r).prod (framed D r)) (framed (whole J C D) r) :=
  (natural J C D r).regular

theorem clutching_app (x : (framed C r).Pt R) (y : (framed D r).Pt R) :
    framedPoints _ _ _ ((clutching J C D r).app (pair x y)) =
      glue J (framedPoints C r R x) (framedPoints D r R y) := by
  rw [clutching,NaturalMap.regular_app]
  exact Equiv.apply_symm_apply _ _

variable {C D r}

theorem glue_continuous {Y : Type*} [TopologicalSpace Y] {x : Y → Frame C r ℂ} {y : Y → Frame D r ℂ}
    (hx : Continuous fun z => (x z).curve) (hy : Continuous fun z => (y z).curve) :
    Continuous fun z => (glue J (x z) (y z)).curve := by
  let X := (framedPoints C r ℂ).symm ∘ x
  let W := (framedPoints D r ℂ).symm ∘ y
  have a : Continuous X :=
    (framedComplex C r).symm.continuous.comp (hx.subtype_mk (fun _ => rfl)) |>.congr fun z =>
      congrArg (framedPoints C r ℂ).symm (Frame.fromCurve_curve (x z))
  have b : Continuous W :=
    (framedComplex D r).symm.continuous.comp (hy.subtype_mk (fun _ => rfl)) |>.congr fun z =>
      congrArg (framedPoints D r ℂ).symm (Frame.fromCurve_curve (y z))
  have c : Continuous (fun z => pair (X z) (W z)) :=
    (Affine.homeo _ _).symm.continuous.comp (a.prodMk b)
  have h := (regular_continuous (clutching J C D r)).comp c
  refine ((framedComplex _ _).continuous.comp h).subtypeVal.congr fun z => ?_
  change (framedPoints _ _ ℂ ((clutching J C D r).app (pair (X z) (W z)))).curve = _
  rw [clutching_app]
  simp only [X,W,Function.comp_apply,Equiv.apply_symm_apply]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
