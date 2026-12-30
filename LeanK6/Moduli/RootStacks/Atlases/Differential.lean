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

public import LeanK6.Moduli.RootStacks.Atlases.Velocities
public import LeanK6.Moduli.RootStacks.Atlases.Maps
public import LeanK6.Rigidity.BoundaryForms.Direction
public import LeanK6.Moduli.Stacks.NormalAction.Form

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

abbrev Directions (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] := (stack r (Fact.out : 2 ≤ m)).K.E

def post {V W X : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] (i : W →ₗ[ℂ] X) (a : Tangent.RealMap V W) :
    Tangent.RealMap V X :=
  letI := Module.restrictScalars ℝ ℂ W
  letI := IsScalarTower.restrictScalars ℝ ℂ W
  letI := Module.restrictScalars ℝ ℂ X
  letI := IsScalarTower.restrictScalars ℝ ℂ X
  (i.restrictScalars ℝ).comp a

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

abbrev Field := ∀ x : Room m r, Tangent.RealMap (Directions m r) (E.fiber (point x.base))

def form : Field E := fun x =>
  post (E.parallel (x:=toCurves.obj (rootPoint x.label.proj)) (shift x)).toLinearMap
    (atLift hm (E.pull toCurves) (E.pullH toCurves c) x.label)

theorem form_apply (x : Room m r) (v : Directions m r) :
    form E c x v = E.parallel (x:=toCurves.obj (rootPoint x.label.proj)) (shift x)
      (atLift hm (E.pull toCurves) (E.pullH toCurves c) x.label v) := rfl

theorem from_model (p q : Labelled m r) :
    ((canonical m r).lift E ss c).val _ _ ((realize m r).map (modelEdge p q 1)) =
      lifted hm (E.pull toCurves) (E.pullH toCurves c) p q p := by
  have e := model_edge hm _ (to_admissible.semisimple E ss) (E.pullH toCurves c) p q
  rw [to_representative] at e
  rw [← to_model]
  exact e

theorem omega_lift (p : Labelled m r) :
    (NormalAction.sphereNormal r hm).omega (E.pull (labels m r))
      ((display m r).admissible.semisimple E ss) (E.pullH (labels m r) c) (spherePoint p) =
      atLift hm (E.pull toCurves) (E.pullH toCurves c) p := by
  have t := (display m r).agrees E ss c (modelPoint p)
  have w : (NormalAction.sphereNormal r hm).potential (E.pull (labels m r))
      ((NormalAction.sphereNormal r hm).canonical.lift _ ((display m r).admissible.semisimple E ss)
        (E.pullH (labels m r) c)) (spherePoint p) =ᶠ[𝓝 (0 : Directions m r)]
      fun z => RootForms.lifted hm (E.pull toCurves) (E.pullH toCurves c) p ((Ω).K.c p z) p :=
    t.mono fun z h => h.trans (from_model E ss c p ((Ω).K.c p z))
  exact GeneralForms.derivative_congr w

theorem on_labels (x : Room m r) (v : Directions m r) :
    form E c x v = E.parallel (x:=toCurves.obj (rootPoint x.label.proj)) (shift x)
      ((NormalAction.sphereNormal r hm).omega (E.pull (labels m r))
        ((display m r).admissible.semisimple E ss) (E.pullH (labels m r) c) (spherePoint x.label) v) := by
  rw [omega_lift E ss]
  rfl

theorem on_family (g : C(ℝ, Room m r)) (t : ℝ) :
    Atlas.primitive (A:=atlas m r) E ((canonical m r).lift E ss c) (𝟭 _) (Room.bases g) t =
      E.parallel (x:=toCurves.obj (rootPoint (g 0).label.proj)) (shift (g 0))
        (lifted hm (E.pull toCurves) (E.pullH toCurves c) (g 0).label (g t).label (g 0).label) := by
  let a : Path (g 0) (g t) := {
    toFun := fun u => g (u.val * t)
    continuous_toFun := g.continuous.comp (continuous_subtypeVal.mul continuous_const)
    source' := by simp
    target' := by simp }
  exact (square_period E ((canonical m r).lift E ss c) (continuous_path a)
    (shift_zero E ss c (g 0)) (shift_zero E ss c (g t))).trans
    (congrArg (E.parallel (x:=toCurves.obj (rootPoint (g 0).label.proj)) (shift (g 0)))
      (from_model E ss c (g 0).label (g t).label))

def Differentiates (b : E.Z) (a : Field E) : Prop :=
  ∀ (g : C(ℝ, Room m r)) (v : Directions m r), Line hm (Room.labels g) v →
    HasValue (Atlas.primitive (A:=atlas m r) E b (𝟭 _) (Room.bases g)) (a (g 0) v)

theorem differentiates : Differentiates E ((canonical m r).lift E ss c) (form E c) := by
  intro g v h
  rw [form_apply]
  refine (derivative hm _ (to_admissible.semisimple E ss) (E.pullH toCurves c) h).map
    (E.parallel (x:=toCurves.obj (rootPoint (g 0).label.proj)) (shift (g 0))).toLinearMap ?_
  intro t
  rw [on_curve]
  exact on_family E ss c g t

theorem unique (a : Field E) (h : Differentiates E ((canonical m r).lift E ss c) a) :
    a = form E c := by
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨g,rfl,hg,_⟩ := Room.velocities x v 0
  exact (h g v hg).unique (differentiates E ss c g v hg)

end LeanK6.Divisibility.RootSpace
end

