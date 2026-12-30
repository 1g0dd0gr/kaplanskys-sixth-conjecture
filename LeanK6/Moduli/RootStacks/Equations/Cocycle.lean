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

public import LeanK6.Moduli.RootStacks.Equations.Lines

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

variable {t : Test T} {U V W : Tree m}

namespace Coarse

variable (hm : 2 ≤ m)

def link (q : Coarse T R) (h : q.Meets U) (k : Index m) : Rˣ :=
  (Lines.unit hm (inChart_overlap T U) (inChart_self _) k q h).unit

theorem link_complex (q : Coarse T ℂ) (h : q.Meets U) (k : Index m) :
    (q.link hm h k : ℂ) = changeAt hm U T q.curve k :=
  Lines.complex _ _ _ _ _ _

theorem link_map (f : R →+* S) (q : Coarse T R) (h : q.Meets U) (k : Index m) :
    Units.map f.toMonoidHom (q.link hm h k) = (q.push f).link hm (meets_map f h) k :=
  Units.ext ((Lines.transition hm (inChart_overlap T U) (inChart_self _) k).map f q h)

end Coarse

namespace Plot

variable (hm : 2 ≤ m)

def link (p : Plot t U) (b : InChart t V) (k : Index m) : Formula t where
  val q h := ((p.val q h).link hm (p.meet b q h) k : _)
  map f q h := by
    have e := congrArg Units.val ((p.val q h).link_map hm f (p.meet b q h) k)
    refine e.trans ?_
    congr 2
    exact p.map f q h

theorem link_complex (p : Plot t U) (b : InChart t V) (k : Index m)
    (q : Coarse T ℂ) (h : t.Open q) : (p.link hm b k).val q h = changeAt hm V U q.curve k := by
  simp only [link,Coarse.link_complex,p.complex]

theorem link_one (p : Plot t U) (k : Index m) (q : Coarse T R) (h : t.Open q) :
    (p.link hm (fun x o => p.complex x o ▸ (p.val x o).curve_mem) k).val q h = 1 := by
  have g : InChart t U := fun x o => p.complex x o ▸ (p.val x o).curve_mem
  refine (p.link hm g k).equal 1 ?_ q h
  intro x o
  rw [link_complex,change_self hm U (g x o)]; rfl

theorem links (p : Plot t U) (a : InChart t V) (b : InChart t W) (k : Index m)
    (q : Coarse T R) (h : t.Open q) :
    (p.link hm a k).val q h * ((p.step a).link hm b k).val q h =
      (p.link hm b k).val q h := by
  refine (p.link hm a k * (p.step a).link hm b k).equal _ ?_ q h
  intro x o
  change (p.link hm a k).val x o * ((p.step a).link hm b k).val x o = _
  rw [link_complex,link_complex,link_complex,mul_comm]
  exact change_trans hm (b x o) (a x o) (p.complex x o ▸ (p.val x o).curve_mem) k

theorem compatible (p : Plot t U) (a : InChart t V) (k : Index m)
    (q : Coarse T R) (h : t.Open q) :
    (p.link hm a k).val q h * ((p.step a).divisor k).val q h = (p.divisor k).val q h := by
  refine (p.link hm a k * (p.step a).divisor k).equal _ ?_ q h
  intro x o
  change (p.link hm a k).val x o * ((p.step a).divisor k).val x o = _
  rw [link_complex,divisor_complex,divisor_complex]
  exact change_section hm (a x o) (p.complex x o ▸ (p.val x o).curve_mem) k

end Plot

namespace Coarse

variable (hm : 2 ≤ m)

theorem link_one (q : Coarse T R) (k : Index m) : q.link hm q.meets_self k = 1 :=
  Units.ext ((Plot.source (1 : Test T)).link_one hm k q isUnit_one)

theorem link_trans (q : Coarse T R) (h : q.Meets U) (g : q.Meets V) (k : Index m) :
    q.link hm h k * (q.move U h).link hm (meets_move h g) k = q.link hm g k :=
  Units.ext ((Plot.source _).links hm (inChart_left T U V) (inChart_right T U V) k q
    (Test.open_mul.mpr ⟨h,g⟩))

theorem link_inv (q : Coarse T R) (h : q.Meets U) (k : Index m) :
    (q.move U h).link hm (meets_symm h) k = (q.link hm h k)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((q.link_trans hm h q.meets_self k).trans (q.link_one hm k))

theorem link_section (q : Coarse T R) (h : q.Meets U) (k : Index m) :
    (q.link hm h k : R) * (q.move U h).sectionAt k = q.sectionAt k :=
  (Plot.source _).compatible hm (inChart_overlap T U) k q h

end Coarse

end LeanK6.Divisibility.RootAlgebra
end
