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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Discriminant

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

def first (A : FormFamily E) (x : E) (i : A.ι x) (y : E) := Function.invFun (A.classOf x y) i

def localξ (A : FormFamily E) (x : E) (i : A.ι x) (y : E) := A.ξ y (A.first x i y)

def support (A : FormFamily E) (x : E) := Finset.univ.image (A.ξ x)

theorem support_mem {w : FormSpace E} : w ∈ A.support x ↔ ∃ i, A.ξ x i = w := by
  simp [support]

theorem support_self (A : FormFamily E) (x : E) (i : A.ι x) :
    A.ξ x i ∈ A.support x := support_mem.mpr ⟨i,rfl⟩

theorem first_self (A : FormFamily E) (x : E) (i : A.ι x) : A.first x i x = i := by
  rw [first,A.self]
  exact Function.leftInverse_invFun Function.injective_id i

theorem localξ_self (A : FormFamily E) (x : E) (i : A.ι x) : A.localξ x i x = A.ξ x i := by
  rw [localξ,first_self]

theorem surj (h : x ∈ A.U) : ∀ᶠ y in 𝓝 x, Function.Surjective (A.classOf x y) := by
  filter_upwards [A.group _ h] with y e i
  by_contra n
  have t := e i
  rw [Finset.filter_eq_empty_iff.mpr (fun j _ r => n ⟨j,r⟩),Finset.sum_empty] at t
  exact (A.pos _ _).ne' t

theorem first_near (h : x ∈ A.U) :
    ∀ᶠ y in 𝓝 x, ∀ i, A.classOf x y (A.first x i y) = i :=
  (surj h).mono fun _ t => Function.rightInverse_invFun t

theorem localξ_cont (h : x ∈ A.U) (i : A.ι x) : ContinuousAt (A.localξ x i) x := by
  apply Metric.continuousAt_iff'.mpr
  intro ε p
  filter_upwards [A.near _ h _ p,first_near h] with y a b
  rw [dist_eq_norm,A.localξ_self,localξ]
  simpa only [b] using a (A.first x i y)

theorem graph_near (h : x ∈ A.U) {P : A.ι x → FormSpace E → Prop}
    (p : ∀ i, ∀ᶠ w in 𝓝 (A.ξ x i), P i w) :
    ∀ᶠ y in 𝓝 x, ∀ i, P (A.classOf x y i) (A.ξ y i) := by
  have a (i) : ∀ᶠ d in 𝓝 (0:ℝ), ∀ w, ‖w-A.ξ x i‖ < d → P i w := by
    obtain ⟨r,t,u⟩ := Metric.eventually_nhds_iff.mp (p i)
    filter_upwards [gt_mem_nhds t] with d v w m
    exact u (by rw [dist_eq_norm]; exact m.trans v)
  obtain ⟨d,b,l⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((eventually_all.mpr a).filter_mono nhdsWithin_le_nhds)).exists
  exact (A.near _ h d b).mono fun _ n i => l _ _ (n i)

theorem bounded (h : x ∈ A.U) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ i, ‖A.ξ y i‖ ≤ C := by
  obtain ⟨i,_,q⟩ := Finset.univ.exists_max_image (fun i => ‖A.ξ x i‖) Finset.univ_nonempty
  refine ⟨‖A.ξ x i‖+1,by positivity,graph_near h (P := fun _ w => ‖w‖ ≤ ‖A.ξ x i‖+1) ?_⟩
  intro j
  exact (continuous_norm.continuousAt.eventually (gt_mem_nhds
    ((q j (Finset.mem_univ _)).trans_lt (lt_add_one _)))).mono fun _ t => le_of_lt t

theorem separated_classes (h : x ∈ A.U) :
    ∃ d > 0, ∀ i j, ‖A.ξ x i - A.ξ x j‖ < d → i = j := by
  have a (i j) : ∀ᶠ d in 𝓝 (0:ℝ), ‖A.ξ x i - A.ξ x j‖ < d → i = j := by
    by_cases e : i = j
    · exact .of_forall fun _ _ => e
    have t : 0 < ‖A.ξ x i-A.ξ x j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun l => e (A.inj _ h l)))
    filter_upwards [gt_mem_nhds t] with d u k using (not_lt_of_ge (le_of_lt u) k).elim
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((eventually_all.mpr fun i => eventually_all.mpr (a i)).filter_mono nhdsWithin_le_nhds)).exists

theorem coherent (h : x ∈ A.U) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ j, A.classOf x z j = A.classOf x y (A.classOf y z j) := by
  obtain ⟨d,t,f⟩ := separated_classes h
  have n := A.near _ h (d/3) (by positivity)
  filter_upwards [n,n.eventually_nhds,A.op.eventually_mem h] with y a b m
  filter_upwards [b,A.near y m (d/3) (by positivity)] with z c e i
  apply f
  simp only [← dist_eq_norm] at a c e ⊢
  exact lt_of_le_of_lt (dist_triangle4 _ (A.ξ z i) (A.ξ y (A.classOf y z i)) _)
    (by rw [dist_comm _ (A.ξ z i)]; linarith [a (A.classOf y z i),c i,e i])

namespace Data
variable {D : Data A}

theorem bij_near (h : x ∈ D.good) : ∀ᶠ y in 𝓝 x, Function.Bijective (A.classOf x y) := by
  filter_upwards [surj (D.mem h),D.open_good.eventually_mem h] with y p q
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨p,(D.card q).trans (D.card h).symm⟩

theorem reduce (h : x ∈ D.good) :
    ∀ᶠ y in 𝓝 x, ∀ j, A.first x (A.classOf x y j) y = j :=
  (bij_near h).mono fun _ e => Function.leftInverse_invFun e.1

theorem weight (h : x ∈ D.good) :
    ∀ᶠ y in 𝓝 x, ∀ j, A.m y j = A.m x (A.classOf x y j) := by
  filter_upwards [bij_near h,A.group _ (D.mem h)] with y a b j
  rw [b]
  simp [Finset.sum_filter,a.1.eq_iff]

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
