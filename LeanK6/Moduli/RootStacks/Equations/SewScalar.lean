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

public import LeanK6.Moduli.RootStacks.Equations.SewNaturality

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


variable {Y : Type*} [TopologicalSpace Y]

omit [NeZero r] in
theorem Role.continuous (o : Role t s) {l : Y → Index t → ℂ} {v : Y → Index s → ℂ}
    (f : ∀ i, Continuous fun y => l y i) (g : ∀ j, Continuous fun y => v y j) :
    Continuous fun y => o.eval (l y) (v y) := by
  cases o
  · exact f _
  · exact g _
  · exact (f _).mul (g _)
  · exact continuous_const

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


variable (J : Join t s n a)
variable {x : Y → Frame C r ℂ} {y : Y → Frame D r ℂ} {p : Y → Stable t r} {q : Y → Stable s r}
variable {hp : ∀ z, p z ∈ C.vicinity} {hq : ∀ z, q z ∈ D.vicinity}

theorem cmp_continuous
    (f : ∀ z, standard (hp z) ⟶ (x z).curve) (g : ∀ z, standard (hq z) ⟶ (y z).curve)
    (cp : Continuous p) (cq : Continuous q)
    (hf : ∀ i, Continuous (fun z => (f z).scale i)) (hg : ∀ j, Continuous (fun z => (g z).scale j))
    (k : Index n) : Continuous (fun z => (cmp J (f z) (g z)).scale k) := by
  let l := line J k
  have c : Continuous (fun z => (l.corr (grafted J C D)).lift (p z) (q z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((l.corr (grafted J C D)).continuous (hp z) (hq z)).comp
        (f:=fun a => (p a,q a)) (cp.prodMk cq).continuousAt
  exact c.mul (l.role.continuous (l:=fun z => (f z).scale) (v:=fun z => (g z).scale) hf hg)

omit [NeZero r] in
theorem map_continuous {x' : Y → Frame C' r ℂ} {y' : Y → Frame D' r ℂ}
    (f : ∀ z, Frame.Transport (x z) (x' z)) (g : ∀ z, Frame.Transport (y z) (y' z))
    (hf : ∀ i, Continuous (fun z => ((f z).scale i : ℂ)))
    (hg : ∀ j, Continuous (fun z => ((g z).scale j : ℂ)))
    (k : Index n) : Continuous (fun z => ((map J (f z) (g z)).scale k : ℂ)) :=
  ((line J k).role.continuous (l:=fun z i => ((f z).scale i : ℂ))
    (v:=fun z j => ((g z).scale j : ℂ)) hf hg).congr
      (fun z => ((line J k).role.val (f z).scale (g z).scale).symm)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
