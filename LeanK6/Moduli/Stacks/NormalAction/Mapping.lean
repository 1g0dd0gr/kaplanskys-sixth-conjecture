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

public import LeanK6.Moduli.Stacks.NormalAction.Form
public import LeanK6.Moduli.Stacks.Orbifolds.ActionMap
public import LeanK6.Moduli.Stacks.Uniformization.Sections
public import LeanK6.Rigidity.PeriodForms.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Manifold
variable (X : Manifold)

variable {X} {Y : Manifold} (f : Cover.Map X.M Y.M) (k : X.K.Hol Y.K f.map)

include k in
theorem continuous : Continuous f.map := by
  have eq (p : X.M.space) : Filter.map (X.K.c p) (𝓝 0) = 𝓝 p := by
    have a := X.K.nhds_chart p (ClosedHermitianForm.centre_mem p)
    rw [ClosedHermitianForm.centre] at a
    exact a
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  obtain ⟨φ,hφ,eφ,wφ⟩ := k p
  have t : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [eφ] using hφ.continuousAt.tendsto
  have q := (Y.K.cont (f.map p)).continuousAt
    (Metric.isOpen_ball.mem_nhds (ClosedHermitianForm.centre_mem _))
  rw [ContinuousAt,ClosedHermitianForm.centre] at q
  rw [ContinuousAt,← eq p,tendsto_map'_iff]
  exact (q.comp t).congr' (wφ.mono fun _ h => h.symm)

def morphism : X.atlas.Map Y.atlas :=
  Action.continuousMap f (continuous_induced_rng.mpr
    ((continuous (X:=X) (Y:=Y) f k).comp (Action.chartHomeo X.M).continuous))

theorem chart_germ (p : X.Obj) (φ : X.E → Y.E) (d : ContinuousAt φ 0) (e : φ 0 = 0)
    (w : ∀ᶠ z in 𝓝 0, f.map (X.K.c p.val z) = Y.K.c (f.map p.val) (φ z)) :
    ∀ᶠ z in 𝓝 0, (morphism f k).base.obj (X.normal.c p z) =
      Y.normal.c ((morphism f k).base.obj p) (φ z) := by
  have t : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [e] using d.tendsto
  filter_upwards [X.agrees p,w,t.eventually (Y.agrees ((morphism f k).base.obj p))]
    with z h r s
  rw [h,s]
  exact congrArg Action.Chart.mk r

theorem hol : X.normal.Hol Y.normal (morphism f k) := by
  intro p
  obtain ⟨φ,d,e,w⟩ := k (show X.Obj from p).val
  exact ⟨φ,e,d,chart_germ f k p φ d.continuousAt e w⟩

theorem tangent (p : X.atlas.Orb) :
    ((hol f k).tangentMap p).restrictScalars ℝ =
    BoundaryRigidity.Tangent.direction (s:=X.metric) (t:=Y.metric) k (X.pt p).lift := by
  let φ := (k (X.pt p).lift).choose
  obtain ⟨d,e,w⟩ := (k (X.pt p).lift).choose_spec
  rw [(hol f k).tangent_unique p e d.continuousAt
    (chart_germ f k (X.atlas.point p) φ d.continuousAt e w)]
  exact ((d.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv.symm

end Manifold

end LeanK6.Divisibility.NormalAction
end

