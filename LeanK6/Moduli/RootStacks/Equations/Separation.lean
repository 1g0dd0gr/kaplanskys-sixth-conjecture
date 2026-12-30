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

public import LeanK6.Moduli.RootStacks.Equations.Common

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

variable {U : Tree m}

open LeanK6.PeriodMaps.Spheres

theorem cross_eq {a b c d : ℂ} (h : quot a b = quot c d) : a*d = c*b := by
  by_cases u : b = 0
  · subst b
    by_cases v : d = 0
    · simp [v]
    · simp [quot,v] at h
  by_cases v : d = 0
  · simp [quot,u,v] at h
  rw [quot_of_ne u,quot_of_ne v] at h
  exact (div_eq_div_iff u v).mp (Option.some.inj h)

namespace Plot

variable {t : Test T}

def numerator (p : Plot t U) (i k j : Fin m) : Formula t where
  val q h := ((p.val q h).fraction i k j).1
  map f q h := by
    have e := congrArg Prod.fst ((p.val q h).fraction_map f i k j)
    rw [p.map] at e; exact e

def denominator (p : Plot t U) (i k j : Fin m) : Formula t where
  val q h := ((p.val q h).fraction i k j).2
  map f q h := by
    have e := congrArg Prod.snd ((p.val q h).fraction_map f i k j)
    rw [p.map] at e; exact e

theorem cross (p : Plot t U) (q : Coarse T R) (h : t.Open q) (i k j : Fin m) :
    (q.fraction i k j).1 * ((p.val q h).fraction i k j).2 =
      ((p.val q h).fraction i k j).1 * (q.fraction i k j).2 := by
  exact ((source t).numerator i k j * p.denominator i k j).equal
    (p.numerator i k j * (source t).denominator i k j) (fun x a =>
    cross_eq ((x.fraction_complex i k j).symm.trans
    ((congrArg (fun y : Curves m => y.coords i k j) (p.complex x a).symm).trans
      ((p.val x a).fraction_complex i k j)))) q h

end Plot

namespace Coarse

theorem Common.cross {q : Coarse T R} {p : Coarse U R} (h : q.Common p) (i k j : Fin m) :
    (q.fraction i k j).1 * (p.fraction i k j).2 =
      (p.fraction i k j).1 * (q.fraction i k j).2 := by
  obtain ⟨o,rfl⟩ := h
  exact (Plot.target (inChart_overlap T U)).cross q o i k j

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem push_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (push (T := T) f) :=
  fun _ _ e => ext (funext fun i => hf (congrFun (congrArg shape e) i))
    (funext fun V => hf (congrFun (congrArg normal e) V))

theorem Common.pull (f : R →+* S) (hf : Function.Injective f) {q : Coarse T R} {p : Coarse U R}
    (h : (q.push f).Common (p.push f)) : q.Common p := by
  have e (i k j : Fin m) : (q.fraction i k j).1 * (p.fraction i k j).2 =
      (p.fraction i k j).1 * (q.fraction i k j).2 := by
    apply hf
    rw [map_mul,map_mul]
    have g := h.cross i k j
    rw [← q.fraction_map f,← p.fraction_map f] at g
    exact g
  have o : q.Meets U := by
    refine overlap_iff.mpr fun i j ne k b => ?_
    rcases q.fraction_unit i k j with u|u
    · have v := u.mul (overlap_iff.mp p.meets_self i j ne k b)
      rw [e] at v
      exact (IsUnit.mul_iff.mp v).2
    exact u
  exact ⟨o,push_injective f hf (h.eq.trans (q.move_map f o).symm)⟩

end Coarse

end LeanK6.Divisibility.RootAlgebra
end
