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

public import LeanK6.Moduli.RootStacks.Equations.SewPivots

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

structure GluingFactor (C : Tree t) (D : Tree s) where
  val : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Coarse C R → Coarse D R → Rˣ
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (x : Coarse C R) (y : Coarse D R),
    Units.map f.toMonoidHom (val x y) = val (x.push f) (y.push f)
  lift : ∀ {r : ℕ} [NeZero r], Stable t r → Stable s r → ℂ
  power : ∀ {r : ℕ} [NeZero r] (x : Stable t r) (y : Stable s r)
    (u : Coarse C ℂ) (v : Coarse D ℂ), forget x = u.curve → forget y = v.curve →
    lift x y ^ r = (val u v : ℂ)
  ne : ∀ {r : ℕ} [NeZero r] {x : Stable t r} {y : Stable s r},
    x ∈ C.vicinity → y ∈ D.vicinity → lift x y ≠ 0
  continuous : ∀ {r : ℕ} [NeZero r] {x : Stable t r} {y : Stable s r},
    x ∈ C.vicinity → y ∈ D.vicinity → ContinuousAt (fun z => lift z.1 z.2) (x,y)

namespace GluingFactor

instance : One (GluingFactor C D) := ⟨{
  val _ _ := 1
  natural _ _ _ := map_one _
  lift _ _ := 1
  power _ _ _ _ _ _ := one_pow _
  ne _ _ := one_ne_zero
  continuous _ _ := continuousAt_const }⟩

variable {p : Focus n t} {A : Distance n} {B : Distance t}

def left (u : Pivot p C A B) : GluingFactor C D where
  val x _ := u.unit x
  natural f x _ := u.unit_map f x
  lift x _ := u.root x
  power x _ w _ e _ := u.power x w e
  ne a _ := u.ne a
  continuous a _ := (u.continuous a).comp continuousAt_fst

def right {p : Focus n s} {B : Distance s} (u : Pivot p D A B) : GluingFactor C D where
  val _ y := u.unit y
  natural f _ y := u.unit_map f y
  lift _ y := u.root y
  power _ y _ v _ e := u.power y v e
  ne _ a := u.ne a
  continuous _ a := (u.continuous a).comp continuousAt_snd

instance : Inv (GluingFactor C D) := ⟨fun u => {
  val x y := (u.val x y)⁻¹
  natural f x y := by rw [map_inv,u.natural]
  lift x y := (u.lift x y)⁻¹
  power x y w v e d := by rw [inv_pow,u.power x y w v e d,Units.val_inv_eq_inv_val]
  ne a b := inv_ne_zero (u.ne a b)
  continuous a b := (u.continuous a b).inv₀ (u.ne a b) }⟩

instance : Div (GluingFactor C D) := ⟨fun u v => {
  val x y := u.val x y / v.val x y
  natural f x y := by rw [map_div,u.natural,v.natural]
  lift x y := u.lift x y / v.lift x y
  power x y w z e d := by
    rw [div_pow,u.power x y w z e d,v.power x y w z e d,Units.val_div_eq_div_val]
  ne a b := div_ne_zero (u.ne a b) (v.ne a b)
  continuous a b := (u.continuous a b).div (v.continuous a b) (v.ne a b) }⟩

end GluingFactor

end Sew

end LeanK6.Divisibility.RootAlgebra
end
