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

public import LeanK6.Moduli.RootStacks.Equations.SewCorrection
public import LeanK6.Moduli.RootStacks.Equations.SewRole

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

open Orbifold

def scale (hm : 2 ≤ m) (T U : Tree m) [NeZero r] (x : Stable m r) (g : Gauge m r) (k : Index m) :
    ℂ :=
  rescale hm U T x k * (weightAt hm U g k).val.val

variable {T U : Tree m} [NeZero r] (hm : 2 ≤ m)

theorem scale_section {x y : Stable m r} (hx : x ∈ T.vicinity) (hy : y ∈ U.vicinity)
    {g : Gauge m r} (e : rotate g y = x) (k : Index m) :
    scale hm T U x g k * localRoot U y k = localRoot T x k :=
  (RootCurve.lift hm hx hy g e).sections k

theorem scale_power {x : Stable m r} (hx : x ∈ T.vicinity) (hy : x ∈ U.vicinity) (k : Index m) :
    scale hm T U x 1 k ^ r = changeAt hm U T (forget x) k := by
  rw [scale,weight_one]
  change (rescale hm U T x k * 1) ^ r = _
  rw [mul_one,rescale_power hm hy hx]

theorem graft_mem (h : Grafted J C D G) {x : Stable t r} {y : Stable s r}
    (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity) : J.graft x y ∈ G.vicinity :=
  mem_locus.mp (by rw [Grafted.graft_forget];exact clutch_locus h (mem_locus.mpr hx) (mem_locus.mpr hy))

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]

structure Line (J : Join t s n a) (k : Index n) where
  role : Role t s
  mark : ∀ {R : Type} [CommRing R] (f : Index t → R) (g : Index s → R), (∀ i, f (.inl i) = 0) →
    (∀ j, g (.inl j) = 0) → ∀ i, k = .inl i → role.eval f g = 0
  corr : ∀ {C : Tree t} {D : Tree s} {G : Tree n}, Grafted J C D G → GluingFactor C D
  sections : ∀ {C : Tree t} {D : Tree s} {G : Tree n} (h : Grafted J C D G)
    {r : ℕ} [NeZero r] {x : Stable t r} {y : Stable s r}, x ∈ C.vicinity → y ∈ D.vicinity →
    localRoot G (J.graft x y) k = (corr h).lift x y * role.eval (localRoot C x) (localRoot D y)
  motion : ∀ {C C' : Tree t} {D D' : Tree s} {G G' : Tree n}
    (h : Grafted J C D G) (h' : Grafted J C' D' G')
    {r : ℕ} [NeZero r] {x x' : Stable t r} {y y' : Stable s r} {g : Gauge t r} {u : Gauge s r},
    x ∈ C.vicinity → y ∈ D.vicinity → x' ∈ C'.vicinity → y' ∈ D'.vicinity →
    rotate g x' = x → rotate u y' = y →
    scale Fact.out G G' (J.graft x y) (graftGauge J g u) k * (corr h').lift x' y' =
      (corr h).lift x y * role.eval (scale Fact.out C C' x g) (scale Fact.out D D' y u)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
