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

public import LeanK6.LinkInvariants.ProjectionChange.Planar

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

open Ambient

theorem uniform_slope {F : I → ℝ → E3} {f : ℝ → E3} {X Y : I → ℝ}
    (hf : ∀ i, Differentiable ℝ (F i))
    (h : Tendsto (fun z : I × ℝ => deriv (F z.1) z.2) (l ×ˢ 𝓝 s) (𝓝 (deriv f s)))
    (x : Tendsto X l (𝓝 s)) (y : Tendsto Y l (𝓝 s)) :
    Tendsto (fun i => secantSlope (F i) (deriv f s) (X i) (Y i)) l (𝓝 (deriv f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨U,u,V,v,p⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h _ (half_pos he))
  obtain ⟨a,b,m,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | V x} ∈ 𝓝 s from v)
  filter_upwards [x.eventually (Ioo_mem_nhds m.1 m.2), y.eventually (Ioo_mem_nhds m.1 m.2),
    u] with i hx hy hi
  by_cases hxy : X i = Y i
  · simpa [secantSlope,hxy] using he
  let d := deriv f s
  let g (t : ℝ) := F i t - t • d
  have hg (t : ℝ) : HasDerivAt g (deriv (F i) t - d) t := by
    simpa only [one_smul] using! (hf i t).hasDerivAt.sub ((hasDerivAt_id' t).smul_const d)
  have q := convex_Ioo a b |>.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) (C := ε/2) (by
      intro t ht
      rw [(hg t).deriv,← dist_eq_norm]
      exact (p hi (e ht)).le) hx hy
  have heq : ‖Y i - X i‖ * ‖secantSlope (F i) d (X i) (Y i) - d‖ =
      ‖g (Y i) - g (X i)‖ := by
    rw [← norm_smul, smul_sub,smul_secantSlope]
    congr 1
    unfold g
    module
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))).mp
    (heq.le.trans (q.trans_eq (mul_comm _ _)))) (half_lt_self he)

structure Vary [TopologicalSpace I] (M : I → C1Link C E3) : Prop where
  point : ∀ c, Continuous fun z : I × ℝ => (M z.1).curve c z.2
  tangent : ∀ c, Continuous fun z : I × ℝ => deriv ((M z.1).curve c) z.2

variable [TopologicalSpace I] {N : I → C1Link C E3} {i : I} {X Y : J → ℝ} {P : J → I}

theorem Vary.slope (h : Vary N) (c : C) (p : Tendsto P k (𝓝 i))
    (x : Tendsto X k (𝓝 s)) (y : Tendsto Y k (𝓝 s)) :
    Tendsto (fun j => secantSlope ((N (P j)).curve c) (deriv ((N i).curve c) s) (X j) (Y j))
      k (𝓝 (deriv ((N i).curve c) s)) := by
  apply uniform_slope (fun j => ((N (P j)).smooth c).differentiable one_ne_zero) _ x y
  exact ((h.tangent c).tendsto (i,s)).comp ((p.comp tendsto_fst).prodMk_nhds tendsto_snd)

theorem Vary.local_bound (h : Vary N) (c : C) (p : Tendsto P k (𝓝 i))
    (x : Tendsto X k (𝓝 s)) (y : Tendsto Y k (𝓝 s)) (e : 0 < ε) :
    ∀ᶠ j in k,
      dist ((N (P j)).curve c (X j) - (N i).curve c (X j))
        ((N (P j)).curve c (Y j) - (N i).curve c (Y j)) ≤
        ε * dist ((N i).curve c (X j)) ((N i).curve c (Y j)) := by
  have w := h.slope c p y x
  have v := h.slope c (tendsto_const_nhds (x:=i)) y x
  have b := (w.sub v).norm.eventually_lt (v.norm.const_mul ε)
    (by rw [sub_self,norm_zero];exact mul_pos e (norm_pos_iff.mpr ((N i).immersed c s)))
  filter_upwards [b] with j r
  have u := mul_le_mul_of_nonneg_left r.le (norm_nonneg (X j - Y j))
  rw [← norm_smul,smul_sub,smul_secantSlope,smul_secantSlope, mul_left_comm,
    ← norm_smul,smul_secantSlope] at u
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
  exact u

end LeanK6.Divisibility.Geometry
end

