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

public import LeanK6.Moduli.RootStacks.Equations.Fractions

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

structure Formula (t : Test T) where
  val : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : Coarse T R), t.Open q → R
  map : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (q : Coarse T R) (h : t.Open q),
    f (val q h) = val (q.push f) (t.push f h)

namespace Formula

variable {t : Test T}

theorem unit (a : Formula t) (e : ∀ (q : Coarse T ℂ) (h : t.Open q), IsUnit (a.val q h))
    (q : Coarse T R) (h : t.Open q) : IsUnit (a.val q h) := by
  obtain ⟨B,_,_,d,x,o,f,rfl⟩ := Test.specialize h
  have u : IsUnit (a.val x o) := d.unit fun g => by rw [a.map]; exact e _ _
  rw [← a.map f x o]; exact u.map f

theorem equal (a b : Formula t)
    (e : ∀ (q : Coarse T ℂ) (h : t.Open q), a.val q h = b.val q h)
    (q : Coarse T R) (h : t.Open q) : a.val q h = b.val q h := by
  obtain ⟨B,_,_,d,x,o,f,rfl⟩ := Test.specialize h
  have u : a.val x o = b.val x o := d.equal fun g => by rw [a.map,b.map]; exact e _ _
  rw [← a.map f x o,← b.map f x o,u]

instance : One (Formula t) := ⟨⟨fun _ _ => 1,fun f _ _ => map_one f⟩⟩

instance : Zero (Formula t) := ⟨⟨fun _ _ => 0,fun f _ _ => map_zero f⟩⟩

instance : Mul (Formula t) := ⟨fun a b => ⟨fun q h => a.val q h * b.val q h,
  fun f _ _ => by rw [map_mul,a.map,b.map]⟩⟩

instance : Sub (Formula t) := ⟨fun a b => ⟨fun q h => a.val q h - b.val q h,
  fun f _ _ => by rw [map_sub,a.map,b.map]⟩⟩

def fromTest (a : Test T) : Formula t := ⟨fun q _ => a.val q,fun f q _ => a.map f q⟩

def inv (a : Formula t) (e : ∀ (q : Coarse T ℂ) (h : t.Open q), IsUnit (a.val q h)) :
    Formula t where
  val q h := ↑(a.unit e q h).unit⁻¹
  map f q h := by
    have g : Units.map f.toMonoidHom (a.unit e q h).unit =
        (a.unit e (q.push f) (t.push f h)).unit := Units.ext (a.map f q h)
    exact congrArg Units.val ((map_inv _ _).trans (congrArg Inv.inv g))

theorem inv_complex (a : Formula t) (e : ∀ (q : Coarse T ℂ) (h : t.Open q), IsUnit (a.val q h))
    (q : Coarse T ℂ) (h : t.Open q) : (a.inv e).val q h = (a.val q h)⁻¹ :=
  inv_eq_of_mul_eq_one_right (e q h).mul_val_inv |>.symm

def nodal (V : T.Node) : Formula t := ⟨fun q _ => q.normal V,fun _ _ _ => rfl⟩

def slot (i : T.Free) : Formula t := ⟨fun q _ => q.shape i,fun _ _ _ => rfl⟩

def first (i k j : Fin m) : Formula t :=
  ⟨fun q _ => (q.fraction i k j).1,fun f q _ => congrArg Prod.fst (q.fraction_map f i k j)⟩

def second (i k j : Fin m) : Formula t := fromTest (Coarse.denominatorTest T i k j)

def read (i k j : Fin m)
    (e : ∀ q : Coarse T ℂ, t.Open q → k ∈ support q.curve.coords i j) : Formula t :=
  first i k j * (second i k j).inv (fun q h => (q.fraction_finite i k j).mpr (e q h))

open LeanK6.PeriodMaps.Spheres in
theorem read_complex (i k j : Fin m)
    (e : ∀ q : Coarse T ℂ, t.Open q → k ∈ support q.curve.coords i j)
    (q : Coarse T ℂ) (h : t.Open q) :
    (read i k j e).val q h = value (q.curve.coords i k j) := by
  let d : ∀ (q : Coarse T ℂ) (h : t.Open q), IsUnit ((second i k j : Formula t).val q h) :=
    fun q h => (q.fraction_finite i k j).mpr (e q h)
  change (q.fraction i k j).1 * ((second i k j).inv d).val q h = _
  rw [inv_complex,q.fraction_complex,quot_of_ne ((q.fraction_finite i k j).mpr (e q h)).ne_zero,
    value_coe,div_eq_mul_inv]
  rfl

end Formula

end LeanK6.Divisibility.RootAlgebra
end
