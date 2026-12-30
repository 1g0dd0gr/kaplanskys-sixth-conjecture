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

public import LeanK6.Rigidity.BoundaryArcs.BranchRows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open SNC

namespace Branch.Chart
open Algebraic

variable {α : Type*} {p : List α} {h : 3 ≤ p.length}
  {D : InitialCompactification p h} {L : LinearSystem p h D}
  {c n : ℕ} {w : C(Room c n,L.Space)} {A : Chart L w} {z : Offset c n} {i : Fin c}

namespace Transversal

variable (T : A.Transversal z i)

def fixed (k : Fin c) (hk : k ≠ i) : ℂˣ :=
  Units.mk0 (A.equation (w (fill z i origin)) k) (T.away k hk)

def param (t : ℂ) : Vector c n :=
  (fun k => if hk : k=i then
    (A.pull z i t - A.equation (w (fill z i origin)) i) / deriv (A.pull z i) 0
   else (T.fixed k hk : ℂ) / deriv (A.pull z i) 0,
   fun k => (tangentUnits (Fin n) z.2 k).val)

theorem param_read (t : ℂ) (ht : t ∈ window false) :
    T.param t = (ballReparam c n (fill z i (extendDisk t))).val := by
  refine Prod.ext ?_ rfl
  funext k
  change (if hk : k=i then _ else _) = ((fill z i (extendDisk t)).1 k).val
  by_cases h : k=i
  · subst k
    rw [dite_eq_left rfl,T.center,sub_zero,A.pull_eq z i t ht,transverse z i t ht]
    exact (div_eq_iff T.nonzero).mpr (by rw [T.simple.deriv,mul_comm])
  · rw [dite_eq_right h]
    apply (div_eq_iff T.nonzero).mpr
    change A.equation (w (fill z i origin)) k = _
    rw [A.equation_eq,T.simple.deriv,fill_eq,fill_eq,ite_eq_right h,ite_eq_right h,mul_comm]

theorem param_analytic (u : Disk) : AnalyticAt ℂ T.param u.val := by
  apply AnalyticAt.prod _ analyticAt_const
  apply AnalyticAt.pi
  intro k
  by_cases h : k=i
  · simp only [dite_eq_left h]
    exact ((T.regular u).sub analyticAt_const).div analyticAt_const T.nonzero
  · simp only [dite_eq_right h]
    exact analyticAt_const

include T

theorem analytic (u : Disk) :
    AnalyticAt ℂ (fun t => L.pivotVec A.pivot (w (fill z i (extendDisk t)))) u.val := by
  have mem : T.param u.val ∈ Metric.ball (0:Vector c n) 1 := by
    rw [T.param_read _ u.property]
    exact (ballReparam c n _).property
  apply ((A.analytic _ mem).comp (T.param_analytic u)).congr
  filter_upwards [(window_open false).mem_nhds u.property] with t ht
  change A.inverse (T.param t) = _
  rw [T.param_read _ ht,A.reads]

theorem projective (u : Disk) :
    let F := fun t => (w (fill z i (extendDisk t))).val
    ∃ k : L.Index, F u.val k k ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (fun t => F t j k / F t k k) u.val := by
  intro F
  refine ⟨A.pivot,A.nonzero _,fun j => ?_⟩
  let ev : (L.Index → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact (ev.analyticAt _).comp (T.analytic u)

end Transversal

end Branch.Chart

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
