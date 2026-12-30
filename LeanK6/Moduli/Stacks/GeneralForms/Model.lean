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

public import LeanK6.Moduli.Stacks.GeneralForms.HolomorphicForms
public import LeanK6.Rigidity.PeriodForms.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]

namespace Probe

variable {M : Cover} (s : Model M) (E : LocalSystem (Point M)) (b : E.Z)

def coordinatesAt (p : Point M) (z : s.K.E) : E.fiber p :=
  primitive E b p (s.K.c p.lift z)

def value (p : Point M) : RealMap s.K.E (E.fiber p) := derivative (coordinatesAt s E b p) 0

theorem coordinates_canonical (H : HarmonicPeriod s E b) (p : Point M) (z : s.K.E) :
    coordinatesAt s E b p z =
      s.form (Point.rho E p) (Point.restrict E p (E.classOf b)) (s.K.c p.lift z) p.lift := by
  have h := congrArg (fun c : E.Z => coordinatesAt s E c p z) (harmonic_eq s E b H)
  refine h.trans ?_
  change s.form (Point.rho E p) (Point.restrict E p (E.classOf b))
    ((1 : M.group) • s.K.c p.lift z) p.lift = _
  rw [one_smul]

theorem regular (H : HarmonicPeriod s E b) (p : Point M) :
    Regular (coordinatesAt s E b p) 0 := by
  rw [funext (coordinates_canonical s E b H p)]
  exact (BoundaryRigidity.Tangent.regular s _ (Point.split E H.semisimple p) _).hasDerivative p.lift

theorem form (H : HarmonicPeriod s E b) (p : Point M) (v : s.K.E) :
    value s E b p v = BoundaryRigidity.Tangent.differential s
      (s.form (Point.rho E p) (Point.restrict E p (E.classOf b))) p.lift v := by
  rw [value,funext (coordinates_canonical s E b H p)]
  rfl

theorem canonical_value (ss : E.Semisimple) (c : E.H) (p : Point M) (v : s.K.E) :
    value s E ((Point.canonical theory s).lift E ss c) p v = BoundaryRigidity.Tangent.differential s
      (s.form (Point.rho E p) (Point.restrict E p c)) p.lift v := by
  rw [form s E _ (harmonic_lift s E ss c),(Point.canonical theory s).represents]

end Probe

namespace Test

variable (P : Test A) (E : LocalSystem A) (b : E.Z)

abbrev value (p : Point P.model) : RealMap P.metric.K.E (E.fiber (P.map.obj p)) :=
  Probe.value P.metric (E.pull P.map) (E.pullZ P.map b) p

theorem curve_derivative (h : P.Harmonic E b) (p : Point P.model)
    {γ : ℝ → P.metric.K.E} {v : P.metric.K.E} (hx : γ 0 = 0) (hd : HasDerivAt γ v 0) :
    HasValue (fun t => b.val _ _
      (P.map.map (Point.edge p ⟨P.metric.K.c p.lift (γ t)⟩ 1))) (P.value E b p v) :=
  (Probe.regular _ _ _ h p).value hx hd

variable {F G : A ⥤ B} (α : F ⟶ G) (L : LocalSystem B) (c : L.Z)

theorem transport_value (hf : P.Harmonic (L.pull F) (L.pullZ F c))
    (hg : P.Harmonic (L.pull G) (L.pullZ G c)) (p : Point P.model) (v : P.metric.K.E) :
    P.value (L.pull G) (L.pullZ G c) p v =
      L.parallel (α.app (P.map.obj p)) (P.value (L.pull F) (L.pullZ F c) p v) := by
  have e := (Probe.regular _ _ _ hf p).map (L.parallel (α.app (P.map.obj p))).toLinearMap
    (g := Probe.coordinatesAt _ _ ((L.pull G).pullZ P.map (L.pullZ G c)) p)
    (Eventually.of_forall (fun z => P.transport L c α hf hg
      (Point.edge p ⟨P.metric.K.c p.lift z⟩ 1)))
  exact e.2 v

end Test

end LeanK6.Divisibility.GeneralForms
end
