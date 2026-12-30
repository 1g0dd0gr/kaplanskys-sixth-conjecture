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

public import LeanK6.Moduli.Stacks.FiniteDescent.Resolution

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

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem induced_charted (F : A.Map B) : Charted F.induced := by
  rintro x y _ ⟨g,rfl⟩
  exact ⟨F.base.map g,F.map_jump g⟩

structure LocalChart (P : Test A.Orb) (ξ : C(V,A.Obj)) (x : V) where
  test : Test A.Orb
  basic : ∀ {a b : Point test.model} (u : a ⟶ b),
    Point.finish u = a.lift → Vertical (test.map.map u)
  resolve : Resolution test P (𝟭 A.Orb)
  chart : ChartLift A test ξ x

namespace LocalChart

variable {ξ : C(V,A.Obj)} {x : V} (J : LocalChart P ξ x)

def ofLift (D : Covering P) (h : ChartLift A P ξ x) : LocalChart P ξ x where
  test := P
  basic := D.basic
  resolve := direct ⟨identity _,hol_id P.metric,ChartIso.ofEq rfl⟩
  chart := h

include J

theorem regular {E : LocalSystem A.Orb} {b : E.Z} (k : Tested (Presents.tests P) E b) :
    (GeneralForms.chart (A:=A) ξ).RegularAt E b x := by
  have h : J.test.Harmonic E b := J.resolve.harmonic_of_basic (Charted.id A) E b J.basic k.1 (k.2 ())
  exact (J.chart.form E b k.1 h).1

theorem canonical (D : Covering P) (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H) :
    (GeneralForms.chart (A:=A) ξ).RegularAt E (D.canonical.lift E ss c) x :=
  J.regular (D.harmonic E ss c)

end LocalChart

end LeanK6.Divisibility.FiniteDescent
end

