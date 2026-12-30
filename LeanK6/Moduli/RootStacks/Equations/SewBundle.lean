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

public import LeanK6.Moduli.RootStacks.Equations.SewRegular
public import LeanK6.Moduli.RootStacks.Equations.SewScalar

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

open CategoryTheory Orbifold
open scoped CategoryTheory.Prod
open RootSpace
open Moduli.RootCurve




def seed (x : RootCurve m r) : Frame x.tree r ℂ := Frame.fromCurve x rfl

theorem seed_eq (x : RootCurve m r) : (seed x).curve = x := Frame.curve_fromCurve x rfl

variable [Fact (2 ≤ m)] {b b' : RootCurve m r}

theorem eq_scale (e : b = b') (k : Index m) : (eqToHom e).scale k = 1 := by subst b';rfl

def transport (a : b ⟶ b') : Frame.Transport (seed b) (seed b') :=
  Frame.Transport.ofComplex (eqToHom (seed_eq b) ≫ a ≫ eqToHom (seed_eq b').symm)

theorem transport_scale (a : b ⟶ b') (k : Index m) : ((transport a).scale k : ℂ) = a.scale k := by
  change (eqToHom (seed_eq b)).scale k * (a.scale k * (eqToHom (seed_eq b').symm).scale k) = _
  rw [eq_scale,eq_scale,mul_one,one_mul]

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

variable (J : Join t s n a)

def object (x : RootCurve t r) (y : RootCurve s r) : RootCurve n r :=
  (glue J (seed x) (seed y)).curve

theorem object_eq (x : Frame C r ℂ) (y : Frame D r ℂ) :
    object J x.curve y.curve = (glue J x y).curve :=
  congrArg₂ (fun b d => (glue J b d).curve) (Frame.fromCurve_curve x) (Frame.fromCurve_curve y)

theorem fixed_eq {x : RootCurve t r} {y : RootCurve s r} (hx : x.tree = C) (hy : y.tree = D) :
    object J x y = (glue J (Frame.fromCurve x hx) (Frame.fromCurve y hy)).curve := by
  subst C D; rfl

variable {x x' : RootCurve t r} {y y' : RootCurve s r}

def arrow (a : x ⟶ x') (b : y ⟶ y') : object J x y ⟶ object J x' y' :=
  (map J (transport a) (transport b)).complex

theorem arrow_scale (a : x ⟶ x') (b : y ⟶ y') (k : Index n) :
    (arrow J a b).scale k = (line J k).role.eval a.scale b.scale := by
  exact ((line J k).role.val (transport a).scale (transport b).scale).trans
    (congrArg₂ (line J k).role.eval (funext (transport_scale a)) (funext (transport_scale b)))

theorem arrow_eq {x : Frame C r ℂ} {y : Frame D r ℂ} {x' : Frame C' r ℂ} {y' : Frame D' r ℂ}
    (a : Frame.Transport x x') (b : Frame.Transport y y') :
    arrow J a.complex b.complex ≫ eqToHom (object_eq J x' y') =
      eqToHom (object_eq J x y) ≫ (map J a b).complex := by
  apply RootCurve.Arrow.ext
  intro k
  change (arrow J a.complex b.complex).scale k * (eqToHom (object_eq J x' y')).scale k =
    (eqToHom (object_eq J x y)).scale k * ((map J a b).scale k : ℂ)
  rw [eq_scale,eq_scale,arrow_scale,mul_one,one_mul]
  exact ((line J k).role.val a.scale b.scale).symm

def functor (r : ℕ) : RootCurve t r × RootCurve s r ⥤ RootCurve n r where
  obj z := object J z.1 z.2
  map f := arrow J f.1 f.2
  map_id z := by
    apply RootCurve.Arrow.ext
    intro k
    rw [arrow_scale];exact (line J k).role.one
  map_comp f g := by
    apply RootCurve.Arrow.ext
    intro k
    change _ = (arrow J f.1 f.2).scale k * (arrow J g.1 g.2).scale k
    rw [arrow_scale,arrow_scale,arrow_scale]
    exact ((line J k).role.mul _ _ _ _).symm

end Sew

end LeanK6.Divisibility.RootAlgebra
end
