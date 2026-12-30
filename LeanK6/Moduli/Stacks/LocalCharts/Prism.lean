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

public import LeanK6.Moduli.Stacks.LocalCharts.Intervals
public import LeanK6.Moduli.Stacks.FiniteDescent.Lemma

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Presentations
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

section
variable {X : Type} [Groupoid.{0} X] {F G : X ⥤ B.Orb}
    (φ : ChartIso F G)

include φ in
theorem preserve {x y : X} (g : x ⟶ y) (h : Vertical (F.map g)) :
    Vertical (G.map g) := by
  have k := vertical_comp (vertical_inv (φ.jump x)) (vertical_comp h (φ.jump y))
  rw [φ.arrows.naturality,← Category.assoc,Groupoid.inv_comp,Category.id_comp] at k
  exact k

end

namespace Presents

variable (D : Presents P) (H : Presents Q) {F G : A.Orb ⥤ B.Orb}

include D H in
theorem charted_of_onto (s : Function.Surjective P.map.obj) (φ : P.StackLift Q F) :
    Charted F := by
  intro x y u h
  obtain ⟨p,rfl⟩ := s x
  obtain ⟨q,rfl⟩ := s y
  have := D.full
  obtain ⟨f,rfl⟩ := P.map.map_surjective u
  apply preserve φ.square f
  apply (H.basic ((Point.map φ.map).map f)).mpr
  rw [Point.finish_map,(D.basic f).mp h]
  rfl

variable (E : LocalSystem B.Orb) (ss : E.Semisimple) (c : E.H)
    (f : Charted F) (g : Charted G) (φ : P.StackLift Q F) (ψ : P.StackLift Q G)
    (α : F ⟶ G)

include D f g φ ψ

theorem period_transport {x y : A.Orb} (p : x ⟶ y) :
    (H.canonical.lift E ss c).val _ _ (G.map p) =
    E.parallel (α.app x) ((H.canonical.lift E ss c).val _ _ (F.map p)) :=
  (FiniteDescent.ofPresents D).period_transport (FiniteDescent.ofPresents H) E ss c f g
    (FiniteDescent.direct φ) (FiniteDescent.direct ψ) α p

theorem transport :
    E.pullZ G (H.canonical.lift E ss c) =
      (E.forward α).pushZ (E.pullZ F (H.canonical.lift E ss c)) :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun p =>
    D.period_transport H E ss c f g φ ψ α p)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem chart_transport {ξ : C(V,A.Obj)} {x : V} (h : ChartLift A P ξ x) (v : V) :
    ((chart (A:=A) ξ).map G).form E (H.canonical.lift E ss c) x v =
      E.parallel (α.app (A.vertex (ξ x)))
        (((chart (A:=A) ξ).map F).form E (H.canonical.lift E ss c) x v) :=
  (FiniteDescent.ofPresents D).chart_transport (FiniteDescent.ofPresents H) E ss c f g
    (FiniteDescent.direct φ) (FiniteDescent.direct ψ) α
    (.ofLift (FiniteDescent.ofPresents D) h) v

end Presents

end LeanK6.Divisibility.Presentations
end

