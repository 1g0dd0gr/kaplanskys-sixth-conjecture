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

public import LeanK6.Moduli.Stacks.Uniformization.Gluing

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


variable {ι J : Type} {P : ι → Test A.Orb} {Q : J → Test B.Orb}

namespace Decomposition
variable (D : Decomposition P)

open FiniteDescent (Primitive upstairs)

include D in
theorem existence : Existence P where
  spans := D.spans
  exists_form E s c := by
    obtain ⟨b,rfl⟩ := E.class_surjective c
    let t := (D.semisimple E).mp s
    let L (i : ι) := upstairs (P i) E (t i) (E.classOf b)
    have h (i : ι) : (E.pull (P i).map).classOf (L i) = E.pullH (P i).map (E.classOf b) :=
      (Point.canonical theory (P i).metric).represents _ _ _
    let w (i : ι) := (Primitive.exists_of_class (F:=(P i).map) (E:=E) (b:=b) (h i)).some
    have k (i : ι) : Probe.HarmonicPeriod (P i).metric (E.pull (P i).map) (L i) :=
      Probe.harmonic_lift _ _ _ _
    have v (i : ι) : Probe.Basic (E.pull (P i).map) (L i) := (k i).basic
    refine ⟨D.adjusted E b w,⟨D.normalized E b w v,fun i => ?_⟩,D.represents E b w⟩
    unfold Test.Harmonic
    rw [D.recover E b w v i]
    exact k i

def canonical : Representatives A.Orb := D.existence.canonical

theorem harmonic (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H) :
    Tested P E (D.canonical.lift E s a) :=
  D.existence.harmonic E s a

variable (H : Decomposition Q) {F G : A.Orb ⥤ B.Orb}

def Realizes (P : ι → Test A.Orb) (Q : J → Test B.Orb) (F : A.Orb ⥤ B.Orb) : Prop :=
  ∀ i, ∃ j, Nonempty ((P i).StackLift (Q j) F)

theorem tested (f : Charted F) (u : Realizes P Q F) (E : LocalSystem B.Orb) (s : E.Semisimple)
    (a : E.H) : Tested P (E.pull F) (E.pullZ F (H.canonical.lift E s a)) := by
  have k := H.harmonic E s a
  refine ⟨f.normalized k.1,fun i => ?_⟩
  obtain ⟨j,⟨w⟩⟩ := u i
  exact (P i).stack_harmonic (Q j) _ w E _ k.1 (k.2 j)

theorem admissible (f : Charted F) (u : Realizes P Q F) :
    D.canonical.Admissible H.canonical F where
  semisimple E s := (D.semisimple _).mpr fun i => ((H.tested f u E s 0).2 i).semisimple
  pull E s c := by
    apply (D.harmonic _ _ _).unique (H.tested f u E s c) D.spans
    exact (D.canonical.represents _ _ _).trans (congrArg (E.pullH F) (H.canonical.represents E s c).symm)

end Decomposition

end LeanK6.Divisibility.Uniformization
end

