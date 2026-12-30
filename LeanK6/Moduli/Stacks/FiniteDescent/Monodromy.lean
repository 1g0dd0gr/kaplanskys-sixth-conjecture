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

public import LeanK6.Moduli.Stacks.FiniteDescent.Sheets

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

variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] {F : Y ⥤ X}

theorem conjugate (E : LocalSystem X) {x y : X} (a : x ⟶ y)
    (ss : Semisimple (E.monodromy x)) : Semisimple (E.monodromy y) := by
  let t := (Groupoid.vertexGroupIsomOfMap a).symm
  refine (ss.onto (f:=t.toMonoidHom) t.surjective).transport (E.parallel a) ?_
  intro g v
  change E.parallel a (E.T (a ≫ g ≫ Groupoid.inv a) v) = E.T g (E.T (Groupoid.inv a) v)
  rw [E.comp,E.parallel_T,E.comp]

namespace Sheets

variable (s : Sheets F) (h : s.Lifts) (paths : ∀ x y : Y, Nonempty (x ⟶ y))
    (E : LocalSystem X)
include h paths

theorem semisimple (ss : E.Semisimple) : (E.pull F).Semisimple := by
  intro x
  have := s.index h x (fun i => (paths _ _).some)
  exact finite_restrict _ (F.mapVertexGroup x) (ss (F.obj x))

theorem semisimple_iff : (E.pull F).Semisimple ↔ E.Semisimple := by
  refine ⟨?_,s.semisimple h paths E⟩
  intro ss x
  let i := Classical.arbitrary s.I
  let b := s.tip x i
  have := s.index h b (fun j => (paths _ _).some)
  exact conjugate E (Groupoid.inv (s.meet x i)) (finite_detect _ (F.mapVertexGroup b) (ss b))

end Sheets

theorem connected {M : Cover} (x y : Point M) : Nonempty (x ⟶ y) :=
  ⟨Point.edge _ _ 1⟩

end LeanK6.Divisibility.FiniteDescent
end

