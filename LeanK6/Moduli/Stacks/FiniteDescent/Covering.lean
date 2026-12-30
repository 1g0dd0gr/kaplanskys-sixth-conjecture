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

public import LeanK6.Moduli.Stacks.FiniteDescent.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}


open Presents (tests)

structure Covering (P : Test A.Orb) extends Sheets P.map where
  vertical : ∀ x i, Vertical (meet x i)
  basic : ∀ {x y : Point P.model} (u : x ⟶ y), Point.finish u = x.lift → Vertical (P.map.map u)
  spans : Spans (tests P)
  jump : ∀ {x y : A.Orb} (u : x ⟶ y), Vertical u →
    ∃ σ : Equiv.Perm I, ∀ i, ∃ v : tip x i ⟶ tip y (σ i),
      meet x i ≫ P.map.map v = u ≫ meet y (σ i) ∧ Point.finish v = (tip x i).lift
  image : ∀ {x y : Point P.model} (u : x ⟶ y),
    ∃ σ : Equiv.Perm I, ∀ i, ∃ v : tip (P.map.obj x) i ⟶ tip (P.map.obj y) (σ i),
      Matched P u v (meet (P.map.obj x) i) (meet (P.map.obj y) (σ i))

namespace Covering

variable (D : Covering P)

theorem lifts : D.toSheets.Lifts := by
  intro x y u
  induction D.spans u with
  | image i v =>
    obtain ⟨σ,h⟩ := D.image v
    intro j
    obtain ⟨w,m⟩ := h j
    exact ⟨σ j,w,m.square⟩
  | jump g =>
    obtain ⟨σ,h⟩ := D.jump (A.jump g) ⟨g,rfl⟩
    intro j
    obtain ⟨w,m,k⟩ := h j
    exact ⟨σ j,w,m⟩
  | comp _ _ a b => exact D.toSheets.compose a b

include D

theorem index (x : Point P.model) : (P.map.mapVertexGroup x).range.FiniteIndex :=
  D.toSheets.index D.lifts x (fun _ => Point.edge _ _ 1)

theorem semisimple_iff (E : LocalSystem A.Orb) : (E.pull P.map).Semisimple ↔ E.Semisimple :=
  D.toSheets.semisimple_iff D.lifts connected E

end Covering

end LeanK6.Divisibility.FiniteDescent
end

