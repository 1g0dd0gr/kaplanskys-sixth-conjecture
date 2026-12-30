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

public import LeanK6.LinkInvariants.AmbientIsotopy.Extension
public import LeanK6.LinkInvariants.SmoothApproximation.Sphere

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.LinkApprox
open Set Function Filter Topology Metric

structure AmbientIsotopy (X : Type*) [TopologicalSpace X] where
  flow : unitInterval → X ≃ₜ X
  start : ∀ x, flow 0 x = x
  continuous_flow : Continuous (fun p : unitInterval × X => flow p.1 p.2)
  continuous_inverse : Continuous (fun p : unitInterval × X => (flow p.1).symm p.2)

namespace AmbientIsotopy

variable {X : Type*} [TopologicalSpace X]

def track (A : AmbientIsotopy X) : unitInterval × X ≃ₜ unitInterval × X where
  toFun p := (p.1, A.flow p.1 p.2)
  invFun p := (p.1, (A.flow p.1).symm p.2)
  left_inv p := Prod.ext rfl ((A.flow p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((A.flow p.1).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk A.continuous_flow
  continuous_invFun := continuous_fst.prodMk A.continuous_inverse

def ofCompact [CompactSpace X] [T2Space X] (f : unitInterval → X → X)
    (hc : Continuous (uncurry f)) (hb : ∀ u, Bijective (f u)) (h₀ : ∀ x, f 0 x = x) :
    AmbientIsotopy X := by
  let e (u) := Equiv.ofBijective (f u) (hb u)
  have h (u) : Continuous (e u) :=
    hc.comp (continuous_const.prodMk continuous_id)
  let g (u) := Continuous.homeoOfEquivCompactToT2 (h u)
  let E : unitInterval × X ≃ unitInterval × X :=
    { toFun := fun p => (p.1, g p.1 p.2)
      invFun := fun p => (p.1, (g p.1).symm p.2)
      left_inv := fun p => Prod.ext rfl ((g p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((g p.1).apply_symm_apply p.2) }
  have hE : Continuous E := continuous_fst.prodMk hc
  exact ⟨g, h₀, hc, continuous_snd.comp hE.homeoOfEquivCompactToT2.symm.continuous⟩

end AmbientIsotopy

namespace Stereo

def north (S : Stereo) : S3 := ⟨S.pole, mem_sphere_zero_iff_norm.mpr S.unit⟩

theorem toSphere_ne_north (S : Stereo) (z : E3) : S.toSphere z ≠ S.north :=
  fun h => S.back_ne_pole z (congrArg Subtype.val h)

theorem point_cases (S : Stereo) (x : S3) : x = S.north ∨ ∃ z, x = S.toSphere z := by
  by_cases h : x.val = S.pole
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨S.forward x, Subtype.ext (S.back_forward (norm_eq_of_mem_sphere x) h).symm⟩

end Stereo

namespace Ambient.Shift

variable (d : Shift E3) (S : Stereo)

def prolong (u : unitInterval) (x : S3) : S3 :=
  if x.val = S.pole then x else S.toSphere (d.act u (S.forward x))

@[simp] theorem prolong_north (u : unitInterval) : d.prolong S u S.north = S.north := by
  simp only [prolong, Stereo.north, ite_true]

@[simp] theorem prolong_toSphere (u : unitInterval) (z : E3) :
    d.prolong S u (S.toSphere z) = S.toSphere (d.act u z) := by
  change (if S.back z = S.pole then S.toSphere z else
    S.toSphere (d.act u (S.forward (S.back z)))) = _
  rw [ite_eq_right (S.back_ne_pole z), S.forward_back]

@[simp] theorem prolong_zero (x : S3) : d.prolong S 0 x = x := by
  rcases S.point_cases x with rfl | ⟨z, rfl⟩
  · exact d.prolong_north S _
  · rw [prolong_toSphere, act_zero]

theorem bijective_prolong (u : unitInterval) : Bijective (d.prolong S u) := by
  constructor
  · intro x y he
    rcases S.point_cases x with rfl | ⟨z, rfl⟩ <;>
      rcases S.point_cases y with rfl | ⟨w, rfl⟩
    · rfl
    · rw [prolong_north, prolong_toSphere] at he
      exact (S.toSphere_ne_north _ he.symm).elim
    · rw [prolong_toSphere, prolong_north] at he
      exact (S.toSphere_ne_north _ he).elim
    · rw [prolong_toSphere, prolong_toSphere] at he
      exact congrArg S.toSphere ((d.bijective_act u).1 (S.injective_toSphere he))
  · intro y
    rcases S.point_cases y with rfl | ⟨w, rfl⟩
    · exact ⟨S.north, d.prolong_north S u⟩
    · obtain ⟨z, rfl⟩ := (d.bijective_act u).2 w
      exact ⟨S.toSphere z, d.prolong_toSphere S u z⟩

theorem fixed_open : ∃ U : Set S3, IsOpen U ∧ S.north ∈ U ∧
    ∀ u : unitInterval, EqOn (d.prolong S u) id U := by
  obtain ⟨R, hR⟩ := d.outside
  refine ⟨(S.toSphere '' closedBall 0 R)ᶜ,
    ((isCompact_closedBall _ _).image S.continuous_toSphere).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, _, he⟩
    exact S.toSphere_ne_north z he
  · intro u x hx
    rcases S.point_cases x with rfl | ⟨z, rfl⟩
    · exact d.prolong_north S u
    · have hz : R ≤ ‖z‖ := by
        by_contra! h
        exact hx ⟨z, by rw [mem_closedBall, dist_zero_right]; exact h.le, rfl⟩
      rw [prolong_toSphere, d.act_eq_self (hR z hz)]
      rfl

theorem continuous_prolong : Continuous (uncurry (d.prolong S)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, x⟩
  by_cases hx : x.val = S.pole
  · have hn : x = S.north := Subtype.ext hx
    obtain ⟨U, hU, hp, hu⟩ := d.fixed_open S
    refine continuousAt_snd.congr_of_eventuallyEq ?_
    have he : ∀ᶠ p : unitInterval × S3 in 𝓝 (u, x), p.2 ∈ U :=
      (continuous_snd.tendsto (u, x)).eventually (p := fun z => z ∈ U)
        (hU.mem_nhds (hn.symm ▸ hp))
    exact he.mono fun p h => hu p.1 h
  · let F := fun p : unitInterval × S3 => S.forward p.2.val
    have hv : Continuous (fun p : unitInterval × S3 => p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    have hf : ContinuousAt F (u, x) :=
      (S.smooth_forward (m := 1) (norm_eq_of_mem_sphere x) hx).continuousAt.comp
        (f := fun p : unitInterval × S3 => p.2.val) (x := (u, x)) hv.continuousAt
    have hc : ContinuousAt (fun p : unitInterval × S3 => S.toSphere (d.act p.1 (F p))) (u, x) :=
      S.continuous_toSphere.continuousAt.comp
        (d.continuous_act.continuousAt.comp (continuousAt_fst.prodMk hf))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(hv.continuousAt (x := (u, x))).eventually_ne hx] with p hp
    exact ite_eq_right hp

def isotopy : AmbientIsotopy S3 :=
  AmbientIsotopy.ofCompact (d.prolong S) (d.continuous_prolong S)
    (d.bijective_prolong S) (d.prolong_zero S)

theorem isotopy_toSphere (u : unitInterval) (z : E3) :
    (d.isotopy S).flow u (S.toSphere z) = S.toSphere (d.act u z) :=
  d.prolong_toSphere S u z

theorem isotopy_fixed_open : ∃ U : Set S3, IsOpen U ∧ S.north ∈ U ∧
    ∀ u : unitInterval, EqOn ((d.isotopy S).flow u) id U :=
  d.fixed_open S

end Ambient.Shift

end LeanK6.Divisibility.LinkApprox
