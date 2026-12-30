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

public import LeanK6.Rigidity.DualGraphs.GraphFrames

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 190000

namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology
open LeanK6.Divisibility Moduli
variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} {T : ExpansionData z} {m : ℕ}

namespace PoleChart
variable (R : PoleChart T m) {B C P : T.Component} {i j k : Fin m} {a b d : J}

variable (gl : SphericalChart.StableWitness.Gluing T) {v : J → ℂ → ℂ} {L : Mark.FrameLaurent v}
    (M : T.StableLimit R.anchor L)

include M in
theorem differential_change (a : J) :
    R.tangent v a =ᶠ[𝓝[≠] (0 : ℂ)] R.S.differential gl R.anchor v a * R.tangentUnit gl a := by
  filter_upwards [regular T,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) M.positive)]
    with t q h
  rw [Pi.mul_apply,R.tangent_change gl v a q,R.S.differential_eq gl R.anchor v,chartTangent,
    (M.derivative a t h q.ne).deriv,zoom,R.carrier_eq]
  rfl

include M in
theorem meromorphic_frame (a : J) : MeromorphicAt (R.S.differential gl R.anchor v a) 0 := by
  rw [R.S.differential_eq]
  exact MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨_,_,(M.frame a).analytic 0 (mem_ball_self M.positive),M.tangent_germ a⟩

def markOrder (v : J → ℂ → ℂ) (a : J) := (meromorphicOrderAt (R.tangent v a) 0).untopD 0

include M in
theorem mark_order : R.markOrder v = R.S.order gl R.anchor v := by
  funext a
  obtain ⟨u,h⟩ := R.tangent_regular gl a
  rw [markOrder,StableSections.order,meromorphicOrderAt_congr (R.differential_change gl M a),
    meromorphicOrderAt_mul (R.meromorphic_frame gl M a) u.meromorphicAt,
    u.meromorphicOrderAt_eq,u.analyticOrderAt_eq_zero.mpr h]
  simp

end PoleChart

def StableSections.atlas (S : T.StableSections)
    (A : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    PoleChart T (Fintype.card J - 1) where
  S := S
  anchor := A
  e := Fintype.equivOfCardEq (by
    have h : 3 ≤ (Finset.univ : Finset J).card := A.trans Finset.card_image_le
    rw [Finset.card_univ] at h
    rw [Fintype.card_option,Fintype.card_fin]
    omega)

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
