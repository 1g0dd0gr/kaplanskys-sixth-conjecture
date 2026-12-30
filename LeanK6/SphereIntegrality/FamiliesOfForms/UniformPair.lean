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
public import LeanK6.SphereIntegrality.FamiliesOfForms.DirectionalValues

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

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

variable [FiniteDimensional ℂ E]

theorem probe_radius (m : x ∈ ball p Z.δ) :
    ∃ ε > (0:ℝ), ∀ (i j : A.ι x) (t : Probe E),
      dist t ((x,0),(A.ξ x i,A.ξ x j),0) < ε → ¬Z.probes x t := by
  have h (i j : A.ι x) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t : Probe E,
      dist t ((x,0),(A.ξ x i,A.ξ x j),0) < ε → ¬Z.probes x t := by
    obtain ⟨δ,p,q⟩ := Metric.eventually_nhds_iff.mp (no_probe m (A.ξ x i) (A.ξ x j))
    filter_upwards [gt_mem_nhds p] with ε e t k using q (k.trans e)
  exact ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((eventually_all.mpr fun i => eventually_all.mpr (h i)).filter_mono nhdsWithin_le_nhds)).exists

theorem small_difference (m : x ∈ ball p Z.δ) :
    ∃ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ D.good → ∀ i j,
      ‖Z.function y i - Z.function y j‖ < ε →
      ‖Z.function y i - Z.function y j‖ ≤ ε⁻¹ * ‖y-x‖ * ‖A.ξ y i - A.ξ y j‖ := by
  obtain ⟨ε,k,u⟩ := probe_radius m
  refine ⟨ε,k,?_⟩
  filter_upwards [A.near _ (D.sub (base m)) ε k,ball_mem_nhds x k] with y l b n a i j h
  let r := Z.function y i - Z.function y j
  by_contra! e
  have t : 0 < ‖r‖ := lt_of_le_of_lt (by positivity) e
  let T := r⁻¹ • (A.ξ y i - A.ξ y j).smulRight (y-x)
  have d : ‖T‖ < ε := by
    unfold T
    rw [norm_smul,norm_inv,ContinuousLinearMap.norm_smulRight_apply,
      inv_mul_lt_iff₀ t,mul_comm ‖r‖,mul_comm ‖A.ξ y i - A.ξ y j‖]
    rw [mul_assoc,inv_mul_lt_iff₀ k] at e
    exact e
  apply u (A.classOf x y i) (A.classOf x y j) ((y,r),(A.ξ y i,A.ξ y j),T) ?_
    (Z.condition_of_pair x n a (u := i) (v := j) rfl (norm_pos_iff.mp t))
  simp only [Prod.dist_eq,dist_zero_right,max_lt_iff]
  exact ⟨⟨b,h⟩,⟨by rw [dist_eq_norm]; exact l i,by rw [dist_eq_norm]; exact l j⟩,d⟩

theorem origin_pair (Z : D.Cylinder p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 p, y ∈ D.good → ∀ i j,
      ‖Z.function y i - Z.function y j‖ ≤ C * ‖y-p‖ * ‖A.ξ y i - A.ξ y j‖ := by
  obtain ⟨ε,b,k⟩ := small_difference Z.center
  have l : ∀ᶠ y in 𝓝 p, 3*Z.M*‖y-p‖ < ε/2 := by
    have c : Continuous (fun y => 3*Z.M*‖y-p‖) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos b))
  refine ⟨_,inv_pos.mpr b,?_⟩
  filter_upwards [l,k,ball_mem_nhds _ Z.dp] with y q d m h i j
  have a (i) : ‖Z.function y i‖ ≤ 3*Z.M*‖y-p‖ :=
    base_bound m h _ (A.support_self _ i)
  have g := (norm_sub_le (Z.function y i) (Z.function y j)).trans (add_le_add (a i) (a j))
  by_cases e : y = p
  · have w : ‖y-p‖ = 0 := by simp [e]
    simp only [w,mul_zero,zero_add,zero_mul] at g ⊢
    exact g
  exact d e h i j (g.trans_lt (by linarith))

def PairBound (D : Data A) (H : A.Values ℂ) (x : E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ D.good → ∀ i j,
    A.classOf x y i = A.classOf x y j →
      ‖H y i-H y j‖ ≤ C * ‖y-x‖ * ‖A.ξ y i-A.ξ y j‖

theorem pair_near (Z : D.Cylinder p) :
    ∀ᶠ x in 𝓝 p, PairBound D Z.function x := by
  obtain ⟨C,k,q⟩ := Z.origin_pair
  filter_upwards [q.eventually_nhds,ball_mem_nhds p Z.dp] with x r m
  obtain ⟨ε,b,l⟩ := small_difference m
  refine ⟨_,(inv_pos.mpr b).le,?_⟩
  let t := C * (‖x-p‖+1)
  have t₀ : 0 < t := by unfold t; positivity
  have v := A.near x (D.sub (base m)) (ε/2/t) (by positivity)
  have d : ∀ᶠ y in 𝓝 x, ‖y-p‖ < ‖x-p‖+1 :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [l,r,v,d] with y g u n e h i j a
  by_cases o : y = x
  · subst y
    rw [A.self] at a
    change i = j at a
    simp [a]
  apply g o h
  have w := norm_sub_le (A.ξ y i-A.ξ x (A.classOf x y i)) (A.ξ y j-A.ξ x (A.classOf x y i))
  have z := n j
  rw [← a] at z
  rw [sub_sub_sub_cancel_right] at w
  have b' : ‖A.ξ y i - A.ξ y j‖ < ε / t :=
    (w.trans_lt (add_lt_add (n i) z)).trans_eq (by ring)
  apply (u h i j).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e.le k.le) (norm_nonneg _))
    (by rw [mul_comm]; exact (lt_div_iff₀ t₀).mp b')

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
