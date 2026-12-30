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

public import LeanK6.LinkInvariants.Limits.Corner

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
variable {v w : Fin n → E3} {P : Probe} {A : I → ℝ}

theorem line_strict (j : ℤ) (g : 0 < P (velocity v (vertexIndex n j)))
    (h : r ∈ Icc (0:ℝ) (1/4)) (d : ∀ t ∈ Ioo a b, (n:ℝ)*t-j ∈ Icc r (1-r)) :
    StrictMonoOn (P ∘ curve v r) (Ioo a b) := by
  intro s hs t ht u
  rw [comp_apply,comp_apply,curve_line _ h j (d s hs),curve_line _ h j (d t ht)]
  apply test_along (along_velocity g)
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left u (by exact_mod_cast NeZero.pos n)) _

theorem zero_chart (r : ∀ i, A i ∈ Icc (0:ℝ) (1/4))
    (z : ∀ t, LinearIndependent ℝ ![roundedDirection v t,roundedField w t])
    (p : Tendsto A l (𝓝 0)) (t : ℝ) :
    ∃ L, Chart L l (fun i => curve v (A i)) t (polygonFin w t) := by
  let j := LinkApprox.cell n t
  have u : (n:ℝ)*t-j ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rcases u.1.eq_or_lt with e|e
  · exact corner_chart r z j e.symm
  have m : LinearIndependent ℝ ![velocity v (vertexIndex n j),polygonFin w t] := by
    obtain ⟨u,q⟩ := rounded_edge v w (vertexIndex n j) (Ico_subset_Icc_self u)
    have a := curve_line w (t:=t) ⟨le_rfl,by norm_num⟩ j
      (by rw [sub_zero]; exact Ico_subset_Icc_self (show (n:ℝ)*t-j ∈ Ico (0:ℝ) 1 from
        ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩))
    rw [curve_zero] at a
    rw [a,← u,← q]
    exact z _
  obtain ⟨L,c,d,g,w,_⟩ := choose_test (v:=velocity v (vertexIndex n j))
    (z:=velocity v (vertexIndex n j)) (w:=polygonFin w t) (by intro x _;simpa)
  have b : Tendsto (fun y : I × ℝ => (n:ℝ)*y.2-j) (l ×ˢ 𝓝 t) (𝓝 (n*t-j)) :=
    (tendsto_snd.const_mul (n:ℝ)).sub_const _
  have a : Tendsto (fun y : I × ℝ => A y.1) (l ×ˢ 𝓝 t) (𝓝 0) := p.comp tendsto_fst
  have m := (a.eventually_lt b e).and (b.eventually_lt (a.const_sub (1:ℝ)) (by simpa using u.2))
  obtain ⟨U,hU,V,hV,W⟩ := eventually_prod_iff.mp m
  obtain ⟨a,b,h,u⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {x | V x} ∈ 𝓝 t from hV)
  refine ⟨L,a,b,h,?_⟩
  filter_upwards [tendsto_snd.eventually_ne g,test_near c w tendsto_snd tendsto_const_nhds,
    tendsto_fst.eventually hU] with y m x h
  exact ⟨m,d _,line_strict j x (r _) fun _ a =>
    ⟨(W h (u a)).1.le,(W h (u a)).2.le⟩⟩

def stripe (w : Fin n → E3) (a : ℝ) := polygonFin w ∘ trimmed n a

theorem stripe_sync (h : Width a) (t : ℝ) :
    stripe w a (sync n a t) = roundedField w t := by
  rw [stripe,comp_apply,trimmed_sync _ h,roundedField_pause]

theorem periodic_stripe (w : Fin n → E3) (a : ℝ) : Periodic (stripe w a) 1 := by
  intro t
  rw [stripe,comp_apply,trimmed_add,periodic_polygonFin,comp_apply]

@[simp] theorem stripe_zero (w : Fin n → E3) : stripe w 0 = polygonFin w := by
  funext t
  rw [stripe,comp_apply,trimmed_zero]

theorem rounding_chart (r : ∀ i, A i ∈ Icc (0:ℝ) (1/4)) (g : a ∈ Icc (0:ℝ) (1/4))
    (z : ∀ t, LinearIndependent ℝ ![roundedDirection v t,roundedField w t])
    (p : Tendsto A l (𝓝 a)) (t : ℝ) :
    ∃ L, Chart L l (fun i => curve v (A i)) t (stripe w a t) := by
  rcases g.1.eq_or_lt with h|h
  · subst a
    rw [stripe_zero]
    exact zero_chart r z p _
  have e : Width a := ⟨h,g.2⟩
  have m : LinearIndependent ℝ ![deriv (curve v a) t,stripe w a t] := by
    obtain ⟨u,rfl⟩ := surjective_sync n a t
    rw [deriv_sync _ e,stripe_sync e]
    exact z _
  have u : ∀ᶠ y : I × ℝ in l ×ˢ 𝓝 t, Width (A y.1) :=
    ((p.comp tendsto_fst).eventually (Ioi_mem_nhds h)).mono fun _ e => ⟨e,(r _).2⟩
  exact differentiable_chart m (u.mono fun _ h => (curve_smooth _ h).differentiable one_ne_zero _)
    (derivative_tends _ e (p.comp tendsto_fst) tendsto_snd u)

end LeanK6.Divisibility.LinkLimit
end

