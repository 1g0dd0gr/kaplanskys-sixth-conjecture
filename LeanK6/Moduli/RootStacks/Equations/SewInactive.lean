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

public import LeanK6.Moduli.RootStacks.Equations.SewNode
public import LeanK6.Moduli.RootStacks.Equations.SewCuts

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

open Grafted Orbifold

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


theorem motion_nonzero {G' : Tree n} {k : Index n}
    (h : Grafted J C D G) (h' : Grafted J C' D' G')
    {r : ℕ} [NeZero r] {x x' : Stable t r} {y y' : Stable s r} {g : Gauge t r} {u : Gauge s r}
    (a : x ∈ C.vicinity) (b : y ∈ D.vicinity) (c : x' ∈ C'.vicinity) (d : y' ∈ D'.vicinity)
    (e : rotate g x' = x) (v : rotate u y' = y)
    (o : Role t s) {w w' : ℂ}
    (f : localRoot G (J.graft x y) k = w * o.eval (localRoot C x) (localRoot D y))
    (f' : localRoot G' (J.graft x' y') k = w' * o.eval (localRoot C' x') (localRoot D' y'))
    (ne : o.eval (localRoot C x) (localRoot D y) ≠ 0 ∨
      o.eval (localRoot C' x') (localRoot D' y') ≠ 0) :
    scale hn G G' (J.graft x y) (graftGauge J g u) k * w' =
      w * o.eval (scale ht C C' x g) (scale hs D D' y u) := by
  have l : o.eval (scale ht C C' x g) (scale hs D D' y u) *
      o.eval (localRoot C' x') (localRoot D' y') = o.eval (localRoot C x) (localRoot D y) := by
    rw [Role.mul,funext (scale_section ht a c e),funext (scale_section hs b d v)]
  have z : o.eval (localRoot C' x') (localRoot D' y') ≠ 0 :=
    ne.elim (fun r t => r (l.symm.trans (by rw [t,mul_zero]))) id
  have s : rotate (graftGauge J g u) (J.graft x' y') = J.graft x y :=
    (graft_action J g u x' y').symm.trans (congrArg₂ J.graft e v)
  apply mul_right_cancel₀ z
  rw [mul_assoc,← f',scale_section hn (graft_mem h a b) (graft_mem h' c d) s,mul_assoc,l,f]

def void_line (J : Join t s n a) (Q : Cut n)
    (off : ∀ {C : Tree t} {D : Tree s} {G : Tree n}, Grafted J C D G → Q.val ∉ G.vertices) :
    Line J (.inr Q) where
  role := .empty
  mark _ _ _ _ _ e := nomatch e
  corr _ := 1
  sections := by
    intro C D G h r _ x y _ _
    exact (section_off _ (off h)).trans (one_mul (1 : ℂ)).symm
  motion := by
    intro C C' D D' G G' h h' r _ x x' y y' g u hx hy hx' hy' e v
    exact motion_nonzero (k:=.inr Q) (w:=1) (w':=1) h h' hx hy hx' hy' e v .empty
      ((section_off _ (off h)).trans (one_mul (1 : ℂ)).symm)
      ((section_off _ (off h')).trans (one_mul (1 : ℂ)).symm) (.inl one_ne_zero)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
