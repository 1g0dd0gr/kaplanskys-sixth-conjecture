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

public import LeanK6.Rigidity.BoundaryForms.ChartField
public import LeanK6.Rigidity.BoundaryForms.PullForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter BoundaryRigidity
open scoped Classical RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] {hm : 2 ≤ m} {hn : 2 ≤ n} {f : Twisted m r →* Twisted n r}
    (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (a : L.H)
    {C : Tree m} {p : Labelled m r} (P : Patch C p)

namespace Slice
variable (F : Slice hm hn f) {D : Tree n} (Q : Patch D (F.lift p))

def localSlice : C.Data → D.Data := Patch.express hm hn F.lift P Q

def chartTangent : C.Data →L[ℝ] D.Data :=
  fderiv ℝ (F.localSlice P Q) (Chart.origin C)

theorem localSlice_hol : ContDiffAt ℂ ∞ (F.localSlice P Q) (Chart.origin C) :=
  Patch.smooth_map (f:=F.lift) F.hol P Q

theorem chartTangent_eq (v : C.Data) :
    F.chartTangent P Q v = Q.tangent hn (F.direction p ((P.tangent hm).symm v)) :=
  Patch.derivative_map (f:=F.lift) F.hol P Q v

def chartPull (v : C.Data) : L.fiber (F.base.obj (rootPoint p.proj)) :=
  L.T (F.compare p) (inChart hn L a Q (F.chartTangent P Q v))

include ss

theorem chart_pullback (v : C.Data) : F.chartPull L a P Q v =
    inChart hm (L.pull F.base) (L.pullH F.base a) P v := by
  rw [chartPull,chartTangent_eq,chart_lift hn L ss,ContinuousLinearEquiv.symm_apply_apply,
    F.derivative_compare L ss,L.T_parallel,chart_lift hm _ (F.admissible.semisimple _ ss)]

theorem chart_pullValue (v : C.Data) : F.chartPull L a P Q v =
    F.pullValue L (baseField hn L a) p.proj (fromLift hm p ((P.tangent hm).symm v)) := by
  rw [F.chart_pullback L ss,F.pullValue_eq L ss,
    chart_field hm _ (F.admissible.semisimple L ss)]

theorem chart_ext {R : ∀ x : Stable m r, (stack r hm).K.E →
      L.fiber (F.base.obj (rootPoint x))}
    (h : ∀ {C : Tree m} {p : Labelled m r} (P : Patch C p) {D : Tree n}
      (Q : Patch D (F.lift p)) v,
      F.chartPull L a P Q v = R p.proj (fromLift hm p ((P.tangent hm).symm v)))
    (x : Stable m r) (v : (stack r hm).K.E) :
    F.pullValue L (baseField hn L a) x v = R x v := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨P⟩ := Patch.exists_at p
  obtain ⟨Q⟩ := Patch.exists_at (F.lift p)
  obtain ⟨v,rfl⟩ := (fromLift hm p).surjective v
  obtain ⟨v,rfl⟩ := (P.tangent hm).symm.surjective v
  exact (F.chart_pullValue L ss a P Q v).symm.trans (h P Q v)

theorem chart_zero : (∀ {C : Tree m} {p : Labelled m r} (P : Patch C p) {D : Tree n}
    (Q : Patch D (F.lift p)) v, F.chartPull L a P Q v = 0) ↔ L.pullH F.base a = 0 := by
  refine ⟨fun h => (F.pullValue_zero L ss a).mp (F.chart_ext L ss a (R:=fun _ _ => 0) h),
    fun h _ _ P _ Q v => ?_⟩
  rw [F.chart_pullValue L ss]
  exact (F.pullValue_zero L ss a).mpr h _ _

end Slice

namespace Gluing
variable {B : Type} [Groupoid.{0} B] (U : Gluing B hm hn f)

include ss in
theorem analytic_lemma_4_1 {d d' : B} (γ : d ⟶ d') {D D' : Tree n}
    (Q : Patch D ((U.slice d).lift p)) (Q' : Patch D' ((U.slice d').lift p)) (v : C.Data) :
    (U.slice d').chartPull L a P Q' v =
      L.parallel ((alongPath U.total γ).app (rootPoint p.proj))
        ((U.slice d).chartPull L a P Q v) := by
  rw [(U.slice d').chart_pullValue L ss,(U.slice d).chart_pullValue L ss]
  exact U.lemma_4_1 L ss a γ p.proj _

end Gluing

end LeanK6.Divisibility.RootForms
end

