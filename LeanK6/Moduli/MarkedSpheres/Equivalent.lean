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

public import LeanK6.Moduli.MarkedSpheres.Trivialize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open CategoryTheory LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve

variable (m r : ℕ) [NeZero r] [Fact (2 ≤ m)]

def toRoots : Action.Chart (rooted m r) ⥤ RootCurve m r where
  obj y := fromStable y.val
  map {x y} f := lift Fact.out (around x.val) (around y.val) f.val f.property
  map_id x := lift_id Fact.out (around x.val)
  map_comp {x y z} f g := (lift_comp Fact.out (around x.val) (around y.val) (around z.val)
    (g:=f.val) (t:=g.val) f.property g.property (f ≫ g).property).symm

instance toRoots_equivalence : (toRoots m r).IsEquivalence where
  faithful := ⟨fun {x y} a b e => Subtype.ext
    (lift_unique Fact.out (around x.val) (around y.val) (g:=a.val) (t:=b.val) a.property b.property e)⟩
  full := ⟨fun {x y} f => by
    obtain ⟨g,e,h⟩ := lift_surjective Fact.out (around x.val) (around y.val) f
    exact ⟨⟨g,e⟩,h⟩⟩
  essSurj := ⟨fun A => by
    obtain ⟨x,⟨e⟩⟩ := realize Fact.out A
    exact ⟨⟨x⟩,⟨(Groupoid.isoEquivHom (fromStable x) A).symm e⟩⟩⟩

def gaugeEquivalence : Action.Chart (rooted m r) ≌ RootCurve m r :=
  (toRoots m r).asEquivalence

def labelEquivalence : Action.Chart (labelled m r) ≌ RootCurve m r :=
  (equivalence m r).trans (gaugeEquivalence m r)

end RootCurve

end LeanK6.Divisibility.Moduli
end
