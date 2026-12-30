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

public import LeanK6.Rigidity.AnnularTwists.Radii

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {m : ℕ} {U : Set TwoSphere} {F : Ambient} {a b Q : ℝ}

structure Zone (U : Set TwoSphere) (a b : ℝ) : Prop where
  positive : 0 < a
  le : a ≤ b
  near : ∀ z : ℂ, ‖z‖ < a → (z : TwoSphere) ∈ connectedComponentIn U ((0 : ℂ) : TwoSphere)
  farOut : ∀ z : ℂ, b ≤ ‖z‖ → (z : TwoSphere) ∈ connectedComponentIn U ∞

theorem Outside.zone (h : Outside U F) : ∃ a b, Zone U a b := by
  obtain ⟨a,ha,h₁⟩ := Metric.mem_nhds_iff.mp
    (((open_component h.opened ((0 : ℂ) : TwoSphere)).preimage OnePoint.continuous_coe).mem_nhds
      (show (0 : ℂ) ∈ OnePoint.some ⁻¹' connectedComponentIn U ((0 : ℂ) : TwoSphere)
        from mem_connectedComponentIn h.zero))
  obtain ⟨b,_,h₂⟩ := far (open_component h.opened ∞) (mem_connectedComponentIn h.pole)
  exact ⟨a,max a (b+1),ha,le_max_left _ _,fun _ hz => h₁ (mem_ball_zero_iff.mpr hz),
    fun z hz => h₂ ((exterior_finite _ _).mpr ((lt_add_one _).trans_le ((le_max_right _ _).trans hz)))⟩

def inner (U : Set TwoSphere) (x : Ordered m) : Finset (Fin m) :=
  Finset.univ.filter fun i => ((0 : ℂ) : TwoSphere) ∈ connectedComponentIn U ↑(center x i)

def cells (U : Set TwoSphere) (x : Ordered m) (i : Fin m) : Set ℂ :=
  OnePoint.some ⁻¹' connectedComponentIn U ↑(center x i)

theorem Zone.destination (h : Zone U a b) {x : Ordered m} (hx : Sides x U)
    {r : Fin m → ℝ} (hr : Scale (inner U x) a b Q r) (hq : 1 < Q) (i : Fin m) :
    (hr.conf hq).val i ∈ cells U x i := by
  rw [cells,mem_preimage]
  have e : i ∈ inner U x ↔ ((0 : ℂ) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) := by
    simp [inner]
  by_cases hi : i ∈ inner U x
  · rw [connectedComponentIn_eq (e.mp hi)]
    exact h.near _ ((hr.abs_val hq i).trans_lt (hr.inside i hi))
  rw [connectedComponentIn_eq ((hx i).2.2.resolve_left (mt e.mpr hi))]
  exact h.farOut _ ((hr.outside i hi).le.trans_eq (hr.abs_val hq i).symm)

theorem Zone.path (h : Zone U a b) (hf : Outside U F) {x : Ordered m} (hx : Sides x U)
    {r : Fin m → ℝ} (hr : Scale (inner U x) a b Q r) (hq : 1 < Q) :
    ∃ p : Path x.1 (hr.conf hq), ∀ t i, ((p t).val i : TwoSphere) ∈ U := by
  have hx' : ∀ i, x.1.val i ∈ cells U x i := fun i => mem_connectedComponentIn (hx i).1
  obtain ⟨p⟩ := Rotate.cell_joined (cells U x)
    (fun i => component_away hf.opened (hx i).1)
    (fun i => (open_component hf.opened _).preimage OnePoint.continuous_coe)
    ⟨_,hx'⟩ ⟨_,h.destination hx hr hq⟩
  exact ⟨p.map continuous_subtypeVal,fun t i =>
    connectedComponentIn_subset _ _ ((p t).property i)⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
