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

public import LeanK6.Moduli.Stacks.Uniformization.Metric
public import LeanK6.Moduli.Stacks.Uniformization.PathForms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


def reachable (A : Orbifold.Atlas) : Setoid A.Orb where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    ⟨fun _ => ⟨𝟙 _⟩,fun ⟨p⟩ => ⟨inv p⟩,fun ⟨p⟩ ⟨q⟩ => ⟨p ≫ q⟩⟩

abbrev Region (A : Orbifold.Atlas) := Quotient (reachable A)

def region (x : A.Orb) : Region A := Quotient.mk (reachable A) x

theorem region_eq : region x = region y ↔ Nonempty (x ⟶ y) := by
  refine ⟨Quotient.exact,fun h => ?_⟩
  apply Quotient.sound
  exact h

structure Origins (A : Orbifold.Atlas) where
  atRegion : Region A → A.Orb
  belongs : ∀ i, region (atRegion i) = i

def origins (A : Orbifold.Atlas) : Origins A := ⟨Quotient.out,Quotient.out_eq⟩

namespace Origins
variable (O : Origins A)

def start (x : A.Orb) : O.atRegion (region x) ⟶ x :=
  (region_eq.mp (O.belongs _)).some

def charts (D : Normal A) (i : Region A) := D.presentation (O.atRegion i)

theorem cover (D : Normal A) : Decomposition (O.charts D) where
  full i := inferInstanceAs (projection (O.atRegion i)).Full
  reach x := by
    let p := O.start x
    have e := (same p (pick (arrive p)).path).mp (picked (arrive p)).symm
    exact ⟨region x,⟨arrive p⟩,_,e⟩
  disjoint := by
    intro i j u v p
    let f := (origin (o:=O.atRegion i) u).path
    let g := (origin (o:=O.atRegion j) v).path
    exact (O.belongs i).symm.trans
      ((region_eq.mpr ⟨f ≫ p ≫ inv g⟩).trans (O.belongs j))
  basic i := fun {_ _} p => (Uniformization.basic (o:=O.atRegion i) p).mp

end Origins

end LeanK6.Divisibility.Uniformization
end

