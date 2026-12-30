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

public import LeanK6.Moduli.Stacks.GeneralForms.Coordinate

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

variable {A B D : Orbifold.Atlas}


variable {X : Type} [Groupoid.{0} X] {F G : X ⥤ B.Orb}

structure ChartIso (F G : X ⥤ B.Orb) where
  arrows : F ⟶ G
  jump : ∀ x, ∃ g : B.point (F.obj x) ⟶ B.point (G.obj x), arrows.app x = B.jump g

namespace ChartIso

def ofEq (e : F = G) : ChartIso F G where
  arrows := eqToHom e
  jump x := by
    subst G
    exact ⟨𝟙 _,(B.jump_id _).symm⟩

variable (h : ChartIso F G) (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)

include h

theorem semisimple (ss : (E.pull F).Semisimple) : (E.pull G).Semisimple :=
  fun x => (ss x).transport (E.parallel (h.arrows.app x))
    (fun g v => (E.forward h.arrows).natural g v)

include n

theorem cocycle : E.pullZ G b = (E.forward h.arrows).pushZ (E.pullZ F b) := by
  have hz : E.prism h.arrows b = 0 := by
    funext x
    obtain ⟨g,e⟩ := h.jump x
    change E.parallel (h.arrows.app x) (b.val _ _ (h.arrows.app x)) = 0
    erw [e,n g,map_zero]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [E.prism_coboundary,hz,map_zero]

theorem representative (r : Representatives X) (ss : (E.pull F).Semisimple)
    (k : E.pullZ F b = r.lift (E.pull F) ss (E.pullH F (E.classOf b))) :
    E.pullZ G b = r.lift (E.pull G) (h.semisimple E ss) (E.pullH G (E.classOf b)) := by
  rw [h.cocycle E b n,k,← E.prism_class h.arrows,r.natural]

end ChartIso

theorem chart_harmonic {M : Cover} (s : Model M) {F G : Point M ⥤ B.Orb}
    (h : ChartIso F G) (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    (k : Probe.HarmonicPeriod s (E.pull F) (E.pullZ F b)) :
    Probe.HarmonicPeriod s (E.pull G) (E.pullZ G b) := by
  have e := h.representative E b n (Point.canonical theory s) k.semisimple
    (Probe.harmonic_eq _ _ _ k)
  rw [e]
  exact Probe.harmonic_lift _ _ _ _

namespace Test

variable (P : Test A.Orb) (Q : Test B.Orb) (T : A.Orb ⥤ B.Orb)

structure StackLift where
  map : Cover.Map P.model Q.model
  hol : P.metric.K.Hol Q.metric.K map.map
  square : ChartIso (Point.map map ⋙ Q.map) (P.map ⋙ T)

def Lift.toStack {P : Test A.Orb} {Q : Test B.Orb} {T : A.Orb ⥤ B.Orb} (h : P.Lift Q T) :
    P.StackLift Q T := ⟨h.map,h.hol,ChartIso.ofEq h.square⟩

theorem stack_harmonic (φ : P.StackLift Q T) (E : LocalSystem B.Orb) (b : E.Z)
    (n : Normalized E b) (h : Q.Harmonic E b) :
    P.Harmonic (E.pull T) (E.pullZ T b) :=
  chart_harmonic P.metric φ.square E b n (Probe.harmonic_pull P.metric _ _ h φ.map φ.hol)

end Test


end LeanK6.Divisibility.GeneralForms
end
