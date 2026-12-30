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

public import LeanK6.Rigidity.Pentagon.Comb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 3600

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval

variable {m r : ℕ} [NeZero r]

def step (t : I) : ℝ := t.val / 2

theorem step_le (t : I) : 0 ≤ step t ∧ step t < 1 :=
  ⟨div_nonneg t.property.1 (by norm_num),by unfold step; linarith [t.property.2]⟩

theorem step_continuous : Continuous step :=
  continuous_subtypeVal.div_const _

def marks (m : ℕ) (t : I) (h : 0 < t.val) : {x : Fin m → ℝ // StrictMono x} :=
  ⟨fun i => step t ^ (m-i.val),fun i j e =>
    pow_lt_pow_right_of_lt_one₀ (div_pos h (by norm_num)) (step_le t).2 (by omega)⟩

def sphere (m r : ℕ) [NeZero r] (t : I) : ↥(chamber m r) :=
  if h : 0 < t.val then
    ⟨(realRoots r (marks m t h)).toStable,(realRoots_positive _).chamber⟩
  else ⟨vertex r m,vertex_chamber _⟩

theorem sphere_zero (m r : ℕ) [NeZero r] : (sphere m r 0).val = vertex r m := by
  rw [sphere,dite_eq_right (by simp)]

theorem sphere_positive {t : I} (h : 0 < t.val) :
    (sphere m r t).val = (realRoots r (marks m t h)).toStable := by
  rw [sphere,dite_eq_left h]

def split (i j k : Fin m) (t : I) : ℝ :=
  step t ^ (k.val - j.val) * (1 - step t ^ (j.val - i.val)) / (1 - step t ^ (k.val - i.val))

theorem split_continuous {i j k : Fin m} (hik : i < k) :
    Continuous (split i j k) := by
  exact ((step_continuous.pow _).mul (continuous_const.sub (step_continuous.pow _))).div
    (continuous_const.sub (step_continuous.pow _)) fun t =>
      (sub_pos.mpr (pow_lt_one₀ (step_le t).1 (step_le t).2 (by omega))).ne'

theorem split_marks {i j k : Fin m} (h : i < j) (g : j < k) {t : I} (ht : 0 < t.val) :
    ((marks m t ht).val j - (marks m t ht).val i) /
      ((marks m t ht).val k - (marks m t ht).val i) = split i j k t := by
  have d {a b : Fin m} (ab : a < b) :
      (marks m t ht).val b - (marks m t ht).val a =
        step t ^ (m-b.val) * (1 - step t ^ (b.val-a.val)) := by
    rw [mul_sub,mul_one,← pow_add,show m-b.val + (b.val-a.val) = m-a.val by omega]
    rfl
  have e : step t ^ (m-j.val) = step t ^ (m-k.val) * step t ^ (k.val-j.val) := by
    rw [← pow_add,show m-k.val + (k.val-j.val) = m-j.val by omega]
  have h₀ : 0 < step t := div_pos ht (by norm_num)
  rw [d h,d (h.trans g),e,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ h₀.ne')]
  rfl

theorem split_value {i j k : Fin m} (h : i < j) (g : j < k) (t : I) :
    (sphere m r t).val.val i j k = coord r (split i j k t) := by
  rcases t.property.1.eq_or_lt with e|e
  · have ht : t = 0 := Subtype.ext e.symm
    rw [ht,sphere_zero,vertex_coord _ _ _ h g]
    have d : split i j k 0 = 0 := by
      rw [split,show step 0 = 0 by simp [step],zero_pow (show k.val-j.val ≠ 0 by omega),
        zero_mul,zero_div]
    rw [d,coord,root_zero]
  rw [sphere_positive e,← split_marks h g e]
  exact general_ratio _ _ _ _ h g

theorem sphere_continuous (m r : ℕ) [NeZero r] : Continuous (sphere m r) := by
  apply (coords_embedding m r).isEmbedding.continuous_iff.mpr
  refine continuous_pi fun p => ?_
  change Continuous (fun t => (sphere m r t).val.val p.val.1 p.val.2.1 p.val.2.2)
  simp_rw [split_value p.property.1 p.property.2]
  exact coord_continuous.comp (split_continuous (p.property.1.trans p.property.2))

def labels (m r : ℕ) [NeZero r] : C(I,Labelled m r) :=
  ⟨fun t => lifted (sphere m r t).val,
    lifted_continuousOn.comp_continuous
      (continuous_subtypeVal.comp (sphere_continuous m r)) (fun t => (sphere m r t).property)⟩

theorem labels_positive {t : I} (h : 0 < t.val) :
    (labels m r t).proj = (realRoots r (marks m t h)).toStable :=
  (lifted_proj _).trans (sphere_positive h)

theorem labels_zero (m r : ℕ) [NeZero r] : (labels m r 0).proj = vertex r m :=
  (lifted_proj _).trans (sphere_zero m r)

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
