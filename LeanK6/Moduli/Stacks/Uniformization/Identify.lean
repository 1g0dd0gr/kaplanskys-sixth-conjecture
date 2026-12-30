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

public import LeanK6.Moduli.Stacks.Uniformization.Projection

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


namespace Presentation
variable {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

def seed (P : Test A.Orb) : Point P.model := ⟨P.metric.ne.some⟩

abbrev root (P : Test A.Orb) : A.Orb := P.map.obj (seed P)

def run (P : Test A.Orb) (u : P.model.space) : root P ⟶ P.map.obj ⟨u⟩ :=
  P.map.map (Point.edge (seed P) ⟨u⟩ 1)

def mark (P : Test A.Orb) (u : P.model.space) : Sheet (root P) := arrive (run P u)

def monodromy (P : Test A.Orb) : P.model.group →* (root P ⟶ root P) where
  toFun g := P.map.map (Point.edge (seed P) (seed P) g)
  map_one' := P.map.map_id _
  map_mul' g h := P.map.map_comp (Point.edge (seed P) (seed P) g) (Point.edge _ _ h)

variable (H : Presents P)

include H in
theorem reaches : Reaches (root P) := by
  intro x
  obtain ⟨u,⟨a⟩⟩ := H.reach x
  exact ⟨run P u.lift ≫ A.jump a⟩

def groupEquiv : P.model.group ≃* (root P ⟶ root P) :=
  have := H.full
  have := H.faithful
  MulEquiv.ofBijective (monodromy P)
    ⟨fun _ _ e => P.map.map_injective (X:=seed P) (Y:=seed P) e,
     fun a => P.map.map_surjective a⟩

include H

theorem mark_eq {u v : P.model.space} : mark P u = mark P v ↔ u = v := by
  let a := Point.edge (A:=P.model) ⟨u⟩ ⟨v⟩ 1
  have e : run P u ≫ P.map.map a = run P v := by
    rw [run,← Functor.map_comp]
    change P.map.map (Point.edge (seed P) ⟨v⟩ (1*1)) = _
    rw [one_mul]
    rfl
  rw [mark,mark,same,(IsIso.inv_comp_eq _).mpr e.symm]
  rw [H.basic]
  change (1:P.model.group) • v = u ↔ _
  rw [one_smul,eq_comm]

theorem mark_finish {v : Point P.model} (a : seed P ⟶ v) :
    mark P (Point.finish a) = arrive (P.map.map a) := by
  let b := Point.edge (A:=P.model) ⟨Point.finish a⟩ v (Point.label a)
  have m : Vertical (P.map.map b) := (H.basic b).mpr rfl
  have k : run P (Point.finish a) ≫ P.map.map b = P.map.map a := by
    rw [run,← Functor.map_comp]
    change P.map.map (Point.edge (seed P) v (1 * Point.label a)) = _
    rw [one_mul]
    rfl
  exact (add_jump _ _ m).symm.trans (congrArg arrive k)

theorem onto : Function.Surjective (mark P) := by
  have := H.full
  intro w
  obtain ⟨⟨y,p⟩,rfl⟩ := arrive_surjective w
  obtain ⟨v,⟨a⟩⟩ := H.reach y
  obtain ⟨k,hk⟩ := P.map.map_surjective (X:=seed P) (Y:=v) (p ≫ inv (A.jump a))
  refine ⟨Point.finish k,?_⟩
  rw [mark_finish H,hk]
  exact add_jump p _ (by rw [← Groupoid.inv_eq_inv]; exact vertical_inv ⟨a,rfl⟩)

def identify : P.model.space ≃ Sheet (root P) :=
  Equiv.ofBijective (mark P) ⟨fun _ _ e => (mark_eq H).mp e,onto H⟩

theorem move (g : P.model.group) (v : P.model.space) :
    identify H (g • v) = groupEquiv H g • identify H v := by
  let a := Point.edge (seed P) (seed P) g ≫ Point.edge (seed P) ⟨v⟩ 1
  have k : Point.finish a = g • v := by
    change (g * 1) • v = _
    rw [mul_one]
  change mark P (g • v) = arrive (P.map.map (Point.edge (seed P) (seed P) g) ≫ run P v)
  rw [← k,mark_finish H]
  exact congrArg arrive (P.map.map_comp _ _)

end Presentation

end LeanK6.Divisibility.Uniformization
end

