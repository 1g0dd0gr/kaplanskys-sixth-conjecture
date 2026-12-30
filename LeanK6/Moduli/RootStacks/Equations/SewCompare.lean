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
public import LeanK6.Moduli.RootStacks.Equations.TransportComplex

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
open Moduli.RootCurve

variable [NeZero r]


theorem coeff_power [Fact (2 ≤ m)] {T : Tree m} {x : Frame T r ℂ} {p : Stable m r}
    {hp : p ∈ T.vicinity} (f : standard hp ⟶ x.curve) (k : Index m) :
    f.scale k ^ r = (x.coeff k : ℂ) := by
  have e := f.linear k
  change 1 * _ = changeAt Fact.out T T (forget p) k * (x.coeff k : ℂ) at e
  rw [change_self Fact.out _ (mem_locus.mpr hp),one_mul,one_mul] at e
  exact e

theorem role_ne (o : Role t s) {l : Index t → ℂ} {v : Index s → ℂ}
    (f : ∀ i, l i ≠ 0) (g : ∀ j, v j ≠ 0) : o.eval l v ≠ 0 := by
  cases o
  · exact f _
  · exact g _
  · exact mul_ne_zero (f _) (g _)
  · exact one_ne_zero

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a)
variable {x : Frame C r ℂ} {y : Frame D r ℂ} {p : Stable t r} {q : Stable s r}
variable {hp : p ∈ C.vicinity} {hq : q ∈ D.vicinity}
variable (f : standard hp ⟶ x.curve) (g : standard hq ⟶ y.curve)

def cmp :
    standard (graft_mem (grafted J C D) hp hq) ⟶ (glue J x y).curve where
  eq := by
    change (weld _ x.base y.base).curve = forget (J.graft p q)
    rw [weld_complex,Grafted.graft_forget,show x.base.curve = forget p from f.eq,
      show y.base.curve = forget q from g.eq]
  scale k := ((line J k).corr (grafted J C D)).lift p q * (line J k).role.eval f.scale g.scale
  ne k := mul_ne_zero (((line J k).corr (grafted J C D)).ne hp hq)
    (role_ne (line J k).role f.ne g.ne)
  linear k := by
    change 1 * _ = changeAt hn (whole J C D) (whole J C D) (forget (J.graft p q)) k *
      ((glue J x y).coeff k : ℂ)
    rw [change_self hn _ (mem_locus.mpr (graft_mem (grafted J C D) hp hq)),
      one_mul,one_mul,mul_pow,Role.pow,funext (coeff_power f),funext (coeff_power g),
      GluingFactor.power _ p q x.base y.base f.eq.symm g.eq.symm]
    dsimp only [glue]
    rw [Units.val_mul,Role.val]
  sections k := by
    change _ * (line J k).role.eval x.sectionVal y.sectionVal = localRoot _ _ _
    rw [mul_assoc,Role.mul]
    have a : (fun i => f.scale i * x.sectionVal i) = localRoot C p := funext f.sections
    have b : (fun i => g.scale i * y.sectionVal i) = localRoot D q := funext g.sections
    rw [a,b,(line J k).sections (grafted J C D) hp hq]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
