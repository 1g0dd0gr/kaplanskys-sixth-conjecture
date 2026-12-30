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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Squares

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

abbrev pt (x : P.X) := A.vertex (P.base x)

def connect (e : P.over x = P.over y) : P.pt x ⟶ P.pt y :=
  P.cross ((one_smul M.group _).trans e.symm)

theorem connect_self (x : P.X) : P.connect (x:=x) rfl = 𝟙 _ := P.cross_one x

theorem connect_comp (h : P.over x = P.over y) (k : P.over y = P.over z) :
    P.connect h ≫ P.connect k = P.connect (h.trans k) := P.cross_comp _ _ _ (one_mul _)

theorem connect_cross {g : M.group} (h : P.over x = P.over y) (k : g • P.over z = P.over y)
    (e : g • P.over z = P.over x) : P.connect h ≫ P.cross k = P.cross e :=
  P.cross_comp _ _ _ (one_mul _)

theorem cross_connect {g : M.group} (h : g • P.over y = P.over x) (k : P.over y = P.over z)
    (e : g • P.over z = P.over x) : P.cross h ≫ P.connect k = P.cross e :=
  P.cross_comp _ _ _ (mul_one _)

theorem relative_connect (e : P.over x = P.over y) : P.relative x y (P.connect e) = 1 :=
  P.relative_cross _

def arc (p : Path x y) : P.pt x ⟶ P.pt y := A.segment ⟦p.map P.base.continuous⟧

theorem arc_trans (p : Path x y) (q : Path y z) :
    P.arc (p.trans q) = P.arc p ≫ P.arc q := by
  rw [arc,Path.map_trans]
  exact A.segment_trans ⟦p.map P.base.continuous⟧ ⟦q.map P.base.continuous⟧

theorem arc_refl (x : P.X) : P.arc (Path.refl x) = 𝟙 _ := A.segment_refl _

theorem arc_congr {p q : Path x y} (h : p.Homotopic q) : P.arc p = P.arc q :=
  congrArg A.segment (_root_.Quotient.sound (h.map P.base))

theorem parallel_aux (c d : C(I,P.X)) {g : M.group}
    (k : ∀ s, g • P.over (d s) = P.over (c s)) :
    P.arc (Path.id.map c.continuous) ≫ P.cross (k 1) =
      P.cross (k 0) ≫ P.arc (Path.id.map d.continuous) :=
  A.square (Path.id.map (P.continuous_change c d g k))

theorem parallel {u v : P.X} (p : Path x y) (q : Path u v) {g : M.group}
    (k : ∀ s, g • P.over (q s) = P.over (p s)) (a : g • P.over u = P.over x)
    (b : g • P.over v = P.over y) :
    P.arc p ≫ P.cross b = P.cross a ≫ P.arc q := by
  suffices aux : ∀ {x y u v : P.X} (h : x = p 0) (l : y = p 1) (e : u = q 0) (f : v = q 1)
      (a : g • P.over u = P.over x) (b : g • P.over v = P.over y),
      P.arc ((Path.id.map p.continuous).cast h l) ≫ P.cross b =
        P.cross a ≫ P.arc ((Path.id.map q.continuous).cast e f) from
    aux p.source.symm p.target.symm q.source.symm q.target.symm a b
  rintro x y u v rfl rfl rfl rfl _ _
  exact P.parallel_aux p.toContinuousMap q.toContinuousMap k

theorem parallel_connect {u v : P.X} (p : Path x y) (q : Path u v)
    (k : ∀ s, P.over (p s) = P.over (q s)) (a : P.over x = P.over u) (b : P.over y = P.over v) :
    P.arc p ≫ P.connect b = P.connect a ≫ P.arc q :=
  P.parallel p q (fun s => (one_smul M.group _).trans (k s).symm) _ _

end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

