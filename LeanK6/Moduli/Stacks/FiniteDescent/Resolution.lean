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

public import LeanK6.Moduli.Stacks.FiniteDescent.Domination
public import LeanK6.Moduli.Stacks.FiniteDescent.Presentation
public import LeanK6.Moduli.Stacks.LocalCharts.Charted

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


structure Resolution (P : Test A.Orb) (Q : Test B.Orb) (F : A.Orb ⥤ B.Orb) where
  space : Cover
  metric : Model space
  left : Cover.Map space P.model
  right : Cover.Map space Q.model
  hl : metric.K.Hol P.metric.K left.map
  hr : metric.K.Hol Q.metric.K right.map
  covers : Dominates left
  square : ChartIso (Point.map right ⋙ Q.map) (Point.map left ⋙ P.map ⋙ F)

variable {F G : A.Orb ⥤ B.Orb}

def direct (φ : P.StackLift Q F) : Resolution P Q F where
  space := P.model
  metric := P.metric
  left := identity _
  right := φ.map
  hl := hol_id _
  hr := φ.hol
  covers := dominates_id _
  square := φ.square

namespace Resolution

variable (φ : Resolution P Q F) (h : Charted F) (D : Covering P) (H : Covering Q)
    (E : LocalSystem B.Orb) (b : E.Z)

include φ h in
theorem harmonic_of_basic
    (d : ∀ {x y : Point P.model} (u : x ⟶ y), Point.finish u = x.lift → Vertical (P.map.map u))
    (n : Normalized E b) (k : Q.Harmonic E b) :
    P.Harmonic (E.pull F) (E.pullZ F b) := by
  apply φ.covers.harmonic P.metric φ.metric φ.hl
  · intro x y u hu
    obtain ⟨v,e⟩ := h (d u hu)
    exact (congrArg (b.val _ _) e).trans (n v)
  · exact chart_harmonic φ.metric φ.square E b n
      (Probe.harmonic_pull φ.metric _ _ k φ.right φ.hr)

include φ h D in
theorem harmonic (n : Normalized E b) (k : Q.Harmonic E b) :
    P.Harmonic (E.pull F) (E.pullZ F b) :=
  φ.harmonic_of_basic h E b D.basic n k

include φ h in
theorem admissible : D.canonical.Admissible H.canonical F where
  semisimple E ss := by
    have k := H.harmonic E ss 0
    exact (D.semisimple_iff (E.pull F)).mp (φ.harmonic h D E _ k.1 (k.2 ())).semisimple
  pull E ss c := by
    have k := H.harmonic E ss c
    have a : Tested (Presents.tests P) (E.pull F) (E.pullZ F (H.canonical.lift E ss c)) :=
      ⟨h.normalized k.1,fun _ => φ.harmonic h D E _ k.1 (k.2 ())⟩
    exact (D.harmonic _ _ _).unique a D.spans ((D.canonical.represents _ _ _).trans
      (congrArg (E.pullH F) (H.canonical.represents E ss c).symm))

end Resolution

end LeanK6.Divisibility.FiniteDescent
end

