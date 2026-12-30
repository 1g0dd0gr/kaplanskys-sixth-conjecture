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

public import LeanK6.LinkInvariants.Regularization.Plane

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Spatial Set Function Filter Topology Metric

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3}
  {ε r b x y : ℝ} {i j : Vertex C n}

def disk (v : C → Fin n → E3) (i : Vertex C n) (b : ℝ) := ball (plane (vertex v i)) b

structure Isolated (v : C → Fin n → E3) (r b : ℝ) : Prop where
  width : Width r
  pos : 0 < b
  near : ∀ i ε x, ε ∈ Icc 0 r → |x| ≤ r → plane (arc v i ε x) ∈ disk v i b
  far : ∀ i j, i ≠ j → ∀ ε y, ε ∈ Icc 0 r → |y| ≤ 1 / 2 →
    2 * b < dist (plane (vertex v i)) (plane (arc v j ε y))

theorem arc_limit (v : C → Fin n → E3) (i : Vertex C n) {α : Type*} {l : Filter α}
    {a z : α → ℝ} (ha : Tendsto a l (𝓝 0)) (hn : ∀ᶠ m in l, 0 ≤ a m)
    (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun m => plane (arc v i (a m) (z m))) l (𝓝 (plane (arc v i 0 x))) :=
  (continuous_plane.tendsto _).comp (patch_limit _ _ ha hn hz)

theorem eventually_far (hv : xyRegular v) (hn : 3 ≤ n) (i j : Vertex C n) :
    ∀ᶠ m : ℕ in atTop, i ≠ j → ∀ ε y : ℝ, ε ∈ Icc 0 (1 / m : ℝ) → |y| ≤ 1 / 2 →
      2 * (1 / m : ℝ) < dist (plane (vertex v i)) (plane (arc v j ε y)) := by
  by_contra bad
  obtain ⟨m, hm, hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  simp only [not_forall, not_lt] at hb
  choose hij e y he hy hdist using hb
  have ht := tendsto_mesh hm
  have he' : Tendsto e atTop (𝓝 0) := squeeze_zero (fun a => (he a).1) (fun a => (he a).2) ht
  obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).tendsto_subseq
    (x := y) (fun a => abs_le.mp (hy a))
  have hp := arc_limit v j (he'.comp hφ.tendsto_atTop)
    (Eventually.of_forall fun a => (he (φ a)).1) hlim
  have hd := le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds (x := plane (vertex v i))).dist hp)
    ((ht.comp hφ.tendsto_atTop).const_mul 2) (fun a => hdist (φ a))
  rw [mul_zero] at hd
  exact hij 0 (vertex_arc hv hn (abs_le.mpr hz) (dist_le_zero.mp hd))

theorem eventually_near (v : C → Fin n → E3) (hb : 0 < b) (i : Vertex C n) :
    ∀ᶠ m : ℕ in atTop, ∀ ε x : ℝ, ε ∈ Icc 0 (1 / m : ℝ) → |x| ≤ 1 / m →
      plane (arc v i ε x) ∈ disk v i b := by
  by_contra bad
  obtain ⟨m, hm, hc⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  simp only [not_forall] at hc
  choose e x he hx hbad using hc
  have ht := tendsto_mesh hm
  have he' : Tendsto e atTop (𝓝 0) := squeeze_zero (fun a => (he a).1) (fun a => (he a).2) ht
  have hp := arc_limit v i he' (Eventually.of_forall fun a => (he a).1) (tendsto_of_le_mesh hm hx)
  rw [arc_zero] at hp
  obtain ⟨a,ha⟩ := (hp.eventually (ball_mem_nhds _ hb)).exists
  exact hbad a ha

theorem exists_isolated [Finite C] (hv : xyRegular v) (hn : 3 ≤ n) :
    ∃ r b : ℝ, Isolated v r b := by
  have hf := eventually_all.mpr fun i => eventually_all.mpr (eventually_far hv hn i)
  obtain ⟨m,hfar,hm⟩ := (hf.and (eventually_gt_atTop 0)).exists
  have hm' : 0 < 1 / (m : ℝ) := by positivity
  have hl := eventually_all.mpr (eventually_near v hm')
  obtain ⟨k,hnear,hk⟩ := (hl.and (eventually_gt_atTop 0)).exists
  let r := min (min (1 / (k : ℝ)) (1 / (m : ℝ))) (1 / 4)
  have hr : r ≤ 1 / (k : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hs : r ≤ 1 / (m : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨r, _, ⟨by unfold r; positivity, min_le_right _ _⟩, hm',
    fun i e x he hx => hnear i e x ⟨he.1, he.2.trans hr⟩ (hx.trans hr),
    fun i j hij e x he => hfar i j hij e x ⟨he.1, he.2.trans hs⟩⟩

namespace Isolated

variable (h : Isolated v r b)

include h

theorem disjoint (hij : i ≠ j) : Disjoint (disk v i b) (disk v j b) := by
  have hl := h.far i j hij 0 0 ⟨le_rfl, h.width.1.le⟩ (by norm_num)
  rw [arc_zero] at hl
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hi := mem_ball.mp hp
  have hj := mem_ball.mp hq
  rw [dist_comm] at hi
  linarith [dist_triangle (plane (vertex v i)) p (plane (vertex v j))]

theorem same_vertex {a : ℝ} (he : ε ∈ Icc 0 r) (ha : a ∈ Icc 0 r) (hx : |x| ≤ r)
    (hy : |y| ≤ 1 / 2) (eq : plane (arc v i ε x) = plane (arc v j a y)) : i = j := by
  by_contra ne
  have h₀ := mem_ball.mp (h.near i ε x he hx)
  rw [eq, dist_comm] at h₀
  linarith only [h₀, h.far i j ne a y ha hy, h.pos]

theorem injective (hv : xyRegular v) (hn : 3 ≤ n) (he : ε ∈ Icc 0 r) (hx : |x| ≤ r)
    (hy : |y| ≤ 1 / 2) (eq : plane (arc v i ε x) = plane (arc v j ε y)) :
    i = j ∧ x = y := by
  obtain rfl := h.same_vertex he he hx hy eq
  exact ⟨rfl, plane_patch_injective (hv.projected hn i.1) i.2 ε eq⟩

end Isolated

end LeanK6.Divisibility.Regularization
