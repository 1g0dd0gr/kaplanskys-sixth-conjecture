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

public import LeanK6.Moduli.RootStacks.Equations.SewCompare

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


theorem compatible [Fact (2 ≤ m)] {T U : Tree m} {x : Frame T r ℂ} {x' : Frame U r ℂ}
    {p p' : Stable m r} {hp : p ∈ T.vicinity} {hp' : p' ∈ U.vicinity}
    {f : standard hp ⟶ x.curve} {f' : standard hp' ⟶ x'.curve}
    {v : Frame.Transport x x'} {g : Gauge m r} {e : rotate g p' = p}
    (h : lift Fact.out hp hp' g e ≫ f' = f ≫ v.complex) (i : Index m) :
    scale Fact.out T U p g i * f'.scale i = f.scale i * (v.scale i : ℂ) :=
  congrArg (fun a => a.scale i) h

theorem graft_rotate {p p' : Stable t r} {q q' : Stable s r} {v : Gauge t r} {w : Gauge s r}
    (J : Join t s n a) (e : rotate v p' = p) (d : rotate w q' = q) :
    rotate (graftGauge J v w) (J.graft p' q') = J.graft p q :=
  (graft_action J v w p' q').symm.trans (congrArg₂ J.graft e d)

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a)
variable {x : Frame C r ℂ} {y : Frame D r ℂ} {p : Stable t r} {q : Stable s r}
variable {hp : p ∈ C.vicinity} {hq : q ∈ D.vicinity}
variable (f : standard hp ⟶ x.curve) (g : standard hq ⟶ y.curve)

variable {x' : Frame C' r ℂ} {y' : Frame D' r ℂ} {p' : Stable t r} {q' : Stable s r}
variable {hp' : p' ∈ C'.vicinity} {hq' : q' ∈ D'.vicinity}
variable (f' : standard hp' ⟶ x'.curve) (g' : standard hq' ⟶ y'.curve)

theorem cmp_natural (a : Frame.Transport x x') (b : Frame.Transport y y')
    {v : Gauge t r} {w : Gauge s r} (e : rotate v p' = p) (d : rotate w q' = q)
    (u : lift ht hp hp' v e ≫ f' = f ≫ a.complex)
    (j : lift hs hq hq' w d ≫ g' = g ≫ b.complex) :
    lift hn (graft_mem (grafted J C D) hp hq) (graft_mem (grafted J C' D') hp' hq')
      (graftGauge J v w) (graft_rotate J e d) ≫ cmp J f' g' =
      cmp J f g ≫ (map J a b).complex := by
  apply RootCurve.Arrow.ext
  intro k
  let l := line J k
  change scale hn (whole J C D) (whole J C' D') (J.graft p q) (graftGauge J v w) k *
      ((l.corr (grafted J C' D')).lift p' q' * l.role.eval f'.scale g'.scale) =
      ((l.corr (grafted J C D)).lift p q * l.role.eval f.scale g.scale) *
        (↑(l.role.eval a.scale b.scale) : ℂ)
  rw [← mul_assoc,l.motion (grafted J C D) (grafted J C' D') hp hq hp' hq' e d,mul_assoc,
    Role.mul,funext (compatible (v:=a) u),funext (compatible (v:=b) j),Role.val,mul_assoc,Role.mul]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
