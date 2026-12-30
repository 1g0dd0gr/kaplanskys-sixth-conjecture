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

public import LeanK6.Rigidity.MotionOfMarks.MotionTurns
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData
variable {J : Type} [Fintype J] {z v : J → ℂ → ℂ}
  {T : ExpansionData z} {A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card}
  {L : Mark.FrameLaurent v} (M : T.StableLimit A L)
  (gl : SphericalChart.StableWitness.Gluing T)

def plumbingScalar (C : T.Seam) (t : ℂ) :=
  let e := seam_parent gl C.property
  Classical.epsilon (fun d : ℂ => Rotate.Node.nodeChart (e.offset t) (1,d) ∈ T.edgeFiber e t)

def smoothingOrder (C : T.Seam) : ℕ := analyticOrderNatAt (plumbingScalar gl C) 0

include M in
theorem StableLimit.plumbing_eq (C : T.Seam) (t : ℂ) :
    plumbingScalar gl C t = t ^ T.contact C.val := by
  let e := seam_parent gl C.property
  have h (d : ℂ) : Rotate.Node.nodeChart (e.offset t) (1,d) ∈ T.edgeFiber e t ↔
      d = t ^ T.contact C.val := by
    rw [(M.nodes _ _ e (seam_active gl C) t 1 d).2.2,one_mul]
    rfl
  have w : ∃ d : ℂ, Rotate.Node.nodeChart (e.offset t) (1,d) ∈ T.edgeFiber e t :=
    ⟨_,(h _).mpr rfl⟩
  exact (h _).mp (Classical.epsilon_spec w)

include M in
theorem StableLimit.plumbing_order : smoothingOrder gl =
    fun C : T.Seam => T.contact C.val := by
  funext C
  have h : plumbingScalar gl C = (id : ℂ → ℂ) ^ T.contact C.val :=
    funext (M.plumbing_eq gl C)
  rw [smoothingOrder,h,analyticOrderNatAt_pow analyticAt_id]
  simp [analyticOrderNatAt]

def chartTangent (T : ExpansionData z) (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (v : J → ℂ → ℂ) (i : J) (t : ℂ) : ℂ :=
  deriv (fun u : ℂ => (z i t + u * v i t -
    (T.terminal_parent A i).active.center t) / t ^ T.terminalDepth A i) 0

def tangentOrder (T : ExpansionData z) (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
    (v : J → ℂ → ℂ) (i : J) : ℤ :=
  (meromorphicOrderAt (T.chartTangent A v i) 0).untopD 0

include M in
theorem StableLimit.tangent_germ (i : J) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), T.chartTangent A v i t =
      (t-0) ^ (L.exp i - (T.terminalDepth A i : ℤ)) • L.factor i t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) M.positive)] with t nt ht
  rw [chartTangent,(M.derivative i t ht nt).deriv,(M.frame i).eq_mul t ht nt,
    sub_zero,smul_eq_mul]

include M in
theorem StableLimit.tangent_value (i : J) :
    meromorphicOrderAt (T.chartTangent A v i) 0 =
      ((L.exp i - (T.terminalDepth A i : ℤ) : ℤ) : WithTop ℤ) := by
  have h := (M.frame i).analytic 0 (mem_ball_self M.positive)
  have u : MeromorphicAt (T.chartTangent A v i) 0 :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨_,_,h,M.tangent_germ i⟩
  exact (meromorphicOrderAt_eq_int_iff u).mpr
    ⟨_,h,(M.frame i).nonzero 0 (mem_ball_self M.positive),M.tangent_germ i⟩

theorem StableLimit.tangent_order : T.tangentOrder A v = M.componentFrames.exp := by
  funext i
  rw [tangentOrder,M.tangent_value,WithTop.untopD_coe]
  rfl

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
