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

public import LeanK6.Moduli.Stacks.FiniteDescent.Presentation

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

namespace Presents
variable (D : Presents P)

include D in
theorem existence : Existence (tests P) :=
  (FiniteDescent.ofPresents D).existence

def canonical : Representatives A.Orb := D.existence.canonical

theorem harmonic (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H) :
    Tested (tests P) E (D.canonical.lift E ss c) :=
  D.existence.harmonic E ss c

theorem recognize {E : LocalSystem A.Orb} {b : E.Z} (k : Tested (tests P) E b)
    (ss : E.Semisimple) {c : E.H} (e : E.classOf b = c) :
    b = D.canonical.lift E ss c :=
  k.unique (D.harmonic E ss c) D.spans (e.trans (D.canonical.represents E ss c).symm)

theorem zero_jump (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H) {x y : A.Orb}
    {p : x ⟶ y} (v : Vertical p) : (D.canonical.lift E ss c).val _ _ p = 0 := by
  obtain ⟨g,rfl⟩ := v
  exact (D.harmonic E ss c).1 g

theorem admissible : (Point.canonical theory P.metric).Admissible D.canonical P.map where
  semisimple := D.semisimple
  pull E ss c := by
    have h := Probe.harmonic_eq P.metric _ _ ((D.harmonic E ss c).2 ())
    change E.pullZ P.map (D.canonical.lift E ss c) =
      (Point.canonical theory P.metric).lift (E.pull P.map) (D.semisimple E ss)
        (E.pullH P.map (E.classOf (D.canonical.lift E ss c))) at h
    rw [D.canonical.represents] at h
    exact h.symm

theorem period (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H) {x y : Point P.model}
    (p : x ⟶ y) : (D.canonical.lift E ss c).val _ _ (P.map.map p) =
      Point.integral theory P.metric (E.pull P.map) (E.pullH P.map c) p :=
  congrArg (fun b => b.val x y p) (D.admissible.pull E ss c).symm

theorem unique (r : Representatives A.Orb) (split : (Point.canonical theory P.metric).Admissible r P.map)
    (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H)
    (h : Normalized E (r.lift E ss c)) : r.lift E ss c = D.canonical.lift E ss c :=
  D.recognize ⟨h,fun _ => P.canonical _ split _ _⟩ ss (r.represents E ss c)

end Presents

end LeanK6.Divisibility.Presentations
end

