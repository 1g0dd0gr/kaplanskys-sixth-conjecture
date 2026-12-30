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

public import LeanK6.Moduli.RootStacks.Equations.SewSeam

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

open Grafted

theorem local_one {x : Stable m 1} {T : Tree m} {u : Coarse T ℂ} (e : forget x = u.curve) :
    localRoot T x = u.sectionAt := by
  have h : x ∈ T.vicinity := mem_locus.mp (e.symm ▸ u.curve_mem)
  funext k
  exact (pow_one _).symm.trans ((local_power h k).trans (by rw [e,Coarse.curve_section]))

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


namespace Line
variable {k : Index n} (l : Line J k) (h : Grafted J C D G)

def pulled_section (x : Coarse C R) (y : Coarse D R) : R :=
  ((l.corr h).val x y : R) * l.role.eval x.sectionAt y.sectionAt

theorem section_complex (x : Coarse C ℂ) (y : Coarse D ℂ) :
    (weld h x y).sectionAt k = l.pulled_section h x y := by
  obtain ⟨u,e⟩ := forget_surjective 1 x.curve
  obtain ⟨v,d⟩ := forget_surjective 1 y.curve
  have a : u ∈ C.vicinity := mem_locus.mp (e.symm ▸ x.curve_mem)
  have b : v ∈ D.vicinity := mem_locus.mp (d.symm ▸ y.curve_mem)
  have w : forget (J.graft u v) = (weld h x y).curve := by rw [graft_forget,weld_complex,e,d]
  have g := l.sections h a b
  have p := (l.corr h).power u v x y e d
  rw [pow_one] at p
  rw [local_one w,local_one e,local_one d,p] at g
  exact g

theorem pulled_map (f : R →+* S) (x : Coarse C R) (y : Coarse D R) :
    f (l.pulled_section h x y) = l.pulled_section h (x.push f) (y.push f) := by
  have v : f ((l.corr h).val x y) = ((l.corr h).val (x.push f) (y.push f) : S) :=
    congrArg Units.val ((l.corr h).natural f x y)
  have e : f (l.role.eval x.sectionAt y.sectionAt) =
      l.role.eval (x.push f).sectionAt (y.push f).sectionAt := by
    refine (l.role.map f.toMonoidHom _ _).trans ?_
    exact congrArg₂ l.role.eval (funext fun k => (x.section_push f k).symm)
      (funext fun k => (y.section_push f k).symm)
  rw [pulled_section,map_mul,v,e]; rfl

theorem section_ring (x : Coarse C R) (y : Coarse D R) :
    (weld h x y).sectionAt k = ((l.corr h).val x y : R) * l.role.eval x.sectionAt y.sectionAt := by
  obtain ⟨A,_,_,d,u,v,f,rfl,rfl⟩ := generic_pair x y
  have e : (weld h u v).sectionAt k = l.pulled_section h u v := by
    apply d.equal
    intro g
    rw [← Coarse.section_push,weld_map,l.pulled_map,l.section_complex]
  rw [← weld_map,Coarse.section_push,e,l.pulled_map]
  rfl

end Line

end Sew

end LeanK6.Divisibility.RootAlgebra
end
