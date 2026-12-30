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

public import LeanK6.Moduli.Stacks.LocalCharts.Harmonic
public import LeanK6.Moduli.Stacks.FiniteDescent.Resolution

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
variable (D : Presents P) {F : A.Orb ⥤ B.Orb} (s : Representatives B.Orb)
    (norm : ∀ E ss c, Normalized E (s.lift E ss c))

include norm in
theorem reflect (h : Charted F)
    (a : (Point.canonical theory P.metric).Admissible s (P.map ⋙ F)) :
    D.canonical.Admissible s F where
  semisimple E ss := (D.semisimple_iff (E.pull F)).mp (a.semisimple E ss)
  pull E ss c := by
    apply Eq.symm
    refine D.recognize ⟨h.normalized (norm E ss c),fun _ => ?_⟩ _
      (congrArg (E.pullH F) (s.represents E ss c))
    change Probe.HarmonicPeriod P.metric (E.pull (P.map ⋙ F)) (E.pullZ (P.map ⋙ F) (s.lift E ss c))
    rw [← a.pull E ss c]
    exact Probe.harmonic_lift _ _ _ _

theorem admissible_map (D' : Presents Q) (h : Charted F) (φ : P.StackLift Q F) :
    D.canonical.Admissible D'.canonical F :=
  (FiniteDescent.direct φ).admissible h (FiniteDescent.ofPresents D) (FiniteDescent.ofPresents D')

end Presents

theorem adjust {X : Type} [Groupoid.{0} X] {F G : X ⥤ B.Orb} {t : Representatives X}
    {s : Representatives B.Orb} (norm : ∀ E ss c, Normalized E (s.lift E ss c))
    (h : t.Admissible s F) (i : ChartIso F G) : t.Admissible s G where
  semisimple E ss := i.semisimple E (h.semisimple E ss)
  pull E ss c := by
    have k := i.cocycle E _ (norm E ss c)
    rw [← h.pull] at k
    rw [k,← E.prism_class i.arrows,t.natural]

theorem vertical_injective {F : A.Orb ⥤ B.Orb} {G : B.Orb ⥤ A.Orb}
    (i : ChartIso (G ⋙ F) (𝟭 B.Orb)) (E : LocalSystem B.Orb)
    {b c : E.Z} (n : Normalized E b) (k : Normalized E c)
    (e : E.pullZ F b = E.pullZ F c) : b = c := by
  have h : E.pullZ (G ⋙ F) b = E.pullZ (G ⋙ F) c := congrArg ((E.pull F).pullZ G) e
  have d := i.cocycle E b n
  rw [h,← i.cocycle E c k] at d
  exact d

end LeanK6.Divisibility.Presentations
end

