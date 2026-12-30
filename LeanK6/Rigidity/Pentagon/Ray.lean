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
public import LeanK6.Rigidity.Pentagon.Simplex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

theorem reciprocal :
    Tendsto (fun t : I => (t.val)⁻¹) (𝓝[≠] (0:I)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp ?_
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuous_subtypeVal.tendsto (0:I)).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact lt_of_le_of_ne t.property.1 fun e => ht (Subtype.ext e.symm)

def extensionAt (q : ↥(chamber m r)) (f : ℤ → Config m) (t : I) : ↥(chamber m r) :=
  if t = 0 then q else represented r (linear f t.val⁻¹)

theorem extensionAt_continuous (q : ↥(chamber m r)) (f : ℤ → Config m)
    (h : Tendsto (fun k => represented r (f k)) atTop (𝓝 q)) :
    Continuous (extensionAt q f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases e : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds,show extensionAt q f 0 = q by simp [extensionAt]]
    refine ((linear_limit q f h).comp reciprocal).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ite_eq_right hs).symm
  have h' : (t:ℝ) ≠ 0 := fun ht => e (Subtype.ext ht)
  have c : ContinuousAt (fun t : I => represented r (linear f t.val⁻¹)) t :=
    (represented_continuous.comp (linear_continuous f)).continuousAt.comp
      (continuous_subtypeVal.continuousAt.inv₀ h')
  refine c.congr ?_
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds e] with s hs
  exact (ite_eq_right hs).symm

theorem starting (m r : ℕ) [NeZero r] :
    labels m r 1 = Spheres.lifted (represented r (marks m 1 (by simp))).val :=
  congrArg Spheres.lifted (sphere_positive (r:=r) (by simp : (0:ℝ) < ((1:I):ℝ)))

def smoothLabel (m r : ℕ) [NeZero r] : C(Open m r, Labelled m r) where
  toFun q := Spheres.lifted q.val.val
  continuous_toFun := lifted_continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal) (fun p => p.val.property)

theorem inner_segment {x : Labelled m r} {y z : Open m r}
    {δ : Path x (smoothLabel m r y)} (hδ : SmoothRay δ)
    (h : ∀ t, (δ t).proj ∈ chamber m r) (γ : Path y z) :
    let η := δ.trans (γ.map (smoothLabel m r).continuous)
    SmoothRay η ∧ ∀ t, (η t).proj ∈ chamber m r := by
  have p (t : I) : ((γ.map (smoothLabel m r).continuous) t).proj = (γ t).val.val :=
    lifted_proj _
  constructor
  · intro t ht
    rw [Path.trans_apply]
    split
    · exact hδ _ (mul_pos zero_lt_two (show 0 < (t:ℝ) from ht))
    · rw [p]
      exact (Subtype.property (γ _)).imp fun _ e => e.symm
  · intro t
    rw [Path.trans_apply]
    split
    · exact h _
    · rw [p]
      exact Subtype.property (γ _).val

theorem ray_exists (x : Labelled m r) (hx : x.proj ∈ chamber m r)
    (label : Spheres.lifted x.proj = x) :
    ∃ δ : Path x (labels m r 1), SmoothRay δ ∧ ∀ t, (δ t).proj ∈ chamber m r := by
  let q : ↥(chamber m r) := ⟨x.proj,hx⟩
  obtain ⟨f,h⟩ := configuration_approx q
  have c := extensionAt_continuous q f h
  let a := Ordered.point (r:=r) (f 1)
  let b := Ordered.point (r:=r) (marks m 1 (by simp))
  let δ : Path x (smoothLabel m r a) := {
    toFun := fun s => Spheres.lifted (extensionAt q f s).val
    continuous_toFun := lifted_continuousOn.comp_continuous (continuous_subtypeVal.comp c)
      (fun t => (extensionAt q f t).property)
    source' := by rw [extensionAt,ite_eq_left rfl]; exact label
    target' := by
      rw [extensionAt,ite_eq_right one_ne_zero,Set.Icc.coe_one,inv_one,
        show linear f 1 = f 1 by simpa using linear_at f 1]
      rfl }
  rw [starting]
  let γ := Ordered.interiorPath a b
  refine ⟨δ.trans (γ.map (smoothLabel m r).continuous),inner_segment (δ:=δ) ?_ ?_ γ⟩
  · intro t ht
    change ∃ u : Roots m r, (Spheres.lifted (extensionAt q f t).val).proj = u.toStable
    rw [lifted_proj,extensionAt,ite_eq_right ht.ne']
    exact ⟨_,rfl⟩
  · intro t
    change (Spheres.lifted (extensionAt q f t).val).proj ∈ _
    rw [lifted_proj]
    exact (extensionAt q f t).property

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
