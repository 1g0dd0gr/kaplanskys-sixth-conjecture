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

public import LeanK6.LinkInvariants.Limits.Width

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Regularization
variable {v w : Fin n → E3} {P : Probe} {j : Fin n}

theorem along_velocity (h : 0 < P (velocity v j)) : P (v j) < P (v (j+1)) := by
  rw [velocity,edgeVector,map_smul,smul_eq_mul,map_sub] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg n))

theorem patch_strict (h : 0 < P (velocity v (j-1))) (g : 0 < P (velocity v j)) :
    StrictMono (P ∘ patch v 0 j) := by
  have u := along_velocity h
  rw [sub_add_cancel] at u
  have p (s t : ℝ) (m : s < t) (d : t ≤ 0) : P (patch v 0 j s) < P (patch v 0 j t) := by
    rw [patch_left _ _ le_rfl (by linarith),patch_left _ _ le_rfl (by linarith)]
    exact test_along u (by linarith)
  have q (s t : ℝ) (m : s < t) (d : 0 ≤ s) : P (patch v 0 j s) < P (patch v 0 j t) := by
    rw [patch_right _ _ le_rfl d,patch_right _ _ le_rfl (d.trans m.le)]
    exact test_along (along_velocity g) m
  intro s t r
  rcases le_or_gt t 0 with d|d
  · exact p s t r d
  rcases le_or_gt 0 s with e|e
  · exact q s t r e
  exact (p s 0 e le_rfl).trans (q 0 t d le_rfl)

theorem corner_strict (j : ℤ) (h : 0 < P (velocity v (vertexIndex n j-1)))
    (g : 0 < P (velocity v (vertexIndex n j))) (hr : r ∈ Icc (0:ℝ) (1/4))
    (d : ∀ t ∈ Ioo a b, |(n:ℝ)*t-j| < 3/4) :
    StrictMonoOn (P ∘ curve v r) (Ioo a b) := by
  rcases hr.1.eq_or_lt with e|e
  · subst r
    intro s hs t ht u
    rw [comp_apply,comp_apply,curve_chart _ hr j (d s hs).le,curve_chart _ hr j (d t ht).le]
    apply patch_strict h g
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left u (by exact_mod_cast NeZero.pos n)) _
  have z : Width r := ⟨e,hr.2⟩
  apply positive_derivative
  intro t ht
  refine ⟨(curve_smooth _ z).differentiable one_ne_zero t,?_⟩
  rw [curve_deriv_at _ z j (d t ht)]
  exact positive_blend h g (phase_mem e _)

theorem corner_chart {A : I → ℝ} (r : ∀ i, A i ∈ Icc (0:ℝ) (1/4))
    (z : ∀ t, LinearIndependent ℝ ![roundedDirection v t,roundedField w t])
    (j : ℤ) (m : (n:ℝ)*t-j = 0) :
    ∃ L, Chart L l (fun i => curve v (A i)) t (polygonFin w t) := by
  have e : polygonFin w t = w (vertexIndex n j) := by
    have h : t = grid n j := (eq_div_iff (by exact_mod_cast NeZero.ne n)).mpr
      ((mul_comm _ _).trans (sub_eq_zero.mp m))
    rw [h,polygonFin,polygon_grid _ (NeZero.pos n)]
    rfl
  rw [e]
  have u (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      LinearIndependent ℝ ![blend (velocity v (vertexIndex n j-1))
        (velocity v (vertexIndex n j)) x,w (vertexIndex n j)] := by
    obtain ⟨p,q⟩ := rounded_corner v w (vertexIndex n j) hx
    rw [← p,← q]
    exact z _
  obtain ⟨L,c,d,g,p,q⟩ := choose_test u
  have e : ∀ᶠ y in 𝓝 t, |(n:ℝ)*y-j| < 3/4 :=
    ((continuous_const.mul continuous_id).sub continuous_const).abs.continuousAt.eventually
      (Iio_mem_nhds (by change |(n:ℝ)*t-j| < 3/4; rw [m,abs_zero]; norm_num))
  obtain ⟨a,b,h,u⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  refine ⟨L,a,b,h,?_⟩
  filter_upwards [tendsto_snd.eventually_ne g,test_near c p tendsto_snd tendsto_const_nhds,
    test_near c q tendsto_snd tendsto_const_nhds] with y m x w
  exact ⟨m,d _,corner_strict j x w (r _) (fun _ a => u a)⟩

end LeanK6.Divisibility.LinkLimit
end

