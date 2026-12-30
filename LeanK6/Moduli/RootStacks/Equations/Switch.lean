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

public import LeanK6.Moduli.RootStacks.Equations.Plot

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

variable {t : Test T} {U V : Tree m}

namespace Coarse

abbrev Meets (q : Coarse T R) (U : Tree m) := (overlap T U).Open q

def move (q : Coarse T R) (U : Tree m) (h : q.Meets U) : Coarse U R :=
  (Plot.target (inChart_overlap T U)).val q h

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem meets_map (f : R →+* S) {q : Coarse T R} (h : q.Meets U) : (q.push f).Meets U :=
  (overlap T U).push f h

theorem move_map (f : R →+* S) (q : Coarse T R) (h : q.Meets U) :
    (q.move U h).push f = (q.push f).move U (meets_map f h) :=
  (Plot.target (inChart_overlap T U)).map f q h

theorem move_complex (q : Coarse T ℂ) (h : q.Meets U) : (q.move U h).curve = q.curve :=
  (Plot.target (inChart_overlap T U)).complex q h

theorem meets_self (q : Coarse T R) : q.Meets T :=
  (Plot.source (1 : Test T)).meet (inChart_self _) q isUnit_one

theorem move_self (q : Coarse T R) : q.move T q.meets_self = q :=
  Plot.equal (Plot.target (inChart_overlap T T)) (Plot.source _) q q.meets_self

theorem meets_symm {q : Coarse T R} (h : q.Meets U) : (q.move U h).Meets T :=
  (Plot.target (inChart_overlap T U)).meet (inChart_self _) q h

end Coarse

namespace Plot

def step (p : Plot t U) (b : InChart t V) : Plot t V where
  val q h := (p.val q h).move V (p.meet b q h)
  map f q h := by
    rw [Coarse.move_map]
    congr 1
    exact p.map f q h
  complex q h := (Coarse.move_complex _ _).trans (p.complex q h)

theorem move_eq (p : Plot t U) (b : InChart t V) (q : Coarse T R) (h : t.Open q) :
    (p.val q h).move V (p.meet b q h) = (target b).val q h :=
  (p.step b).equal _ q h

end Plot

namespace Coarse

theorem move_back {q : Coarse T R} (h : q.Meets U) : (q.move U h).move T (meets_symm h) = q :=
  ((Plot.target (inChart_overlap T U)).step (inChart_self _)).equal (Plot.source _) q h

theorem meets_move {q : Coarse T R} (h : q.Meets U) (g : q.Meets V) :
    (q.move U h).Meets V := by
  have e : (overlap T U * overlap T V).Open q := Test.open_mul.mpr ⟨h,g⟩
  exact ((Plot.source _).step (inChart_left T U V)).meet (inChart_right T U V) q e

theorem move_move {q : Coarse T R} (h : q.Meets U) (g : q.Meets V) :
    (q.move U h).move V (meets_move h g) = q.move V g := by
  have e : (overlap T U * overlap T V).Open q := Test.open_mul.mpr ⟨h,g⟩
  exact (((Plot.source _).step (inChart_left T U V)).step (inChart_right T U V)).equal
    ((Plot.source _).step (inChart_right T U V)) q e

theorem meets_trans {q : Coarse T R} (h : q.Meets U) (g : (q.move U h).Meets V) :
    q.Meets V := by
  have e := meets_move (meets_symm h) g
  rwa [move_back] at e

end Coarse

end LeanK6.Divisibility.RootAlgebra
end
