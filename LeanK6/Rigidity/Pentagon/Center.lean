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

public import LeanK6.Rigidity.Pentagon.Toward
public import LeanK6.Rigidity.Boundary.Chamber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open BoundaryRigidity.RealLift LeanK6.PeriodMaps.Harmonic Pentagon

local instance : Fact (2 ≤ 3) := ⟨by decide⟩
local instance : Fact (2 ≤ 4) := ⟨by decide⟩

def mid : I := ⟨1/2,by norm_num⟩

def line (t : I) : Path t mid where
  toFun s := ⟨(1-(s:ℝ)) * t + s / 2, by
    have := s.property.1
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1,
        mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr t.property.2)]⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; norm_num
  target' := by apply Subtype.ext; norm_num [mid]

theorem line_inside (t s : I) (hs : 0 < s) : 0 < (line t s : ℝ) ∧ (line t s : ℝ) < 1 := by
  change 0 < (1-(s:ℝ)) * t + s / 2 ∧ (1-(s:ℝ)) * t + s / 2 < (1:ℝ)
  have h : 0 < (s:ℝ) := hs
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1,
    mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr t.property.2)]

theorem on_interval {t : I} (δ : Path t mid)
    (h : ∀ s : I, 0 < s → 0 < (δ s : ℝ) ∧ (δ s : ℝ) < 1) :
    SmoothRay (δ.map (BoundaryRigidity.RealLift.segment r).continuous) := by
  intro s hs
  obtain ⟨ht,ht'⟩ := h s hs
  have pos := FractionalLinear.four ht ht'
  change ∃ u : Roots 3 r, (Spheres.lifted (Spheres.edge r (δ s))).proj = u.toStable
  rw [Spheres.lifted_proj,Spheres.edge,dite_eq_left pos]
  exact ⟨_,rfl⟩

theorem on_pentagon {p : Point} (δ : Path p center)
    (h : ∀ s : I, 0 < s → 0 < u (δ s) ∧ u (δ s) < v (δ s) ∧ v (δ s) < 1) :
    SmoothRay (δ.map (polygon r).continuous) := by
  intro s hs
  obtain ⟨hu,hv,hw⟩ := h s hs
  obtain ⟨x,_,e⟩ := polygon_interior (r:=r) _ hu hv hw
  change ∃ u : Roots 4 r, (polygon r (δ s)).proj = u.toStable
  rw [e,Spheres.lifted_proj]
  exact ⟨_,rfl⟩

theorem mid_inside : (BoundaryRigidity.RealLift.segment r mid).proj ∈ chamber 3 r := by
  change (Spheres.lifted (Spheres.edge r mid)).proj ∈ _
  rw [Spheres.lifted_proj]
  exact edge_chamber _

theorem center_inside : (polygon r center).proj ∈ chamber 4 r := by
  change (Spheres.lifted (stable r center).val).proj ∈ _
  rw [Spheres.lifted_proj]
  exact (stable r center).property

def four (r : ℕ) [NeZero r] (t : I) : Labelled 3 r :=
  (on_interval (line t) (line_inside t)).lift mid_inside

def five (r : ℕ) [NeZero r] (p : Point) : Labelled 4 r :=
  (on_pentagon (Pentagon.edge p center) (inward p)).lift center_inside

theorem four_eq (t : I) : four r t = BoundaryRigidity.RealLift.segment r t :=
  (on_interval (line t) (line_inside t)).lift_eq mid_inside

theorem five_eq (p : Point) : five r p = polygon r p :=
  (on_pentagon (Pentagon.edge p center) (inward p)).lift_eq center_inside

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
