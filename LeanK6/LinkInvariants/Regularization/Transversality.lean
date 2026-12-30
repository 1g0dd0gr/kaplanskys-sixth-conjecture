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

public import LeanK6.LinkInvariants.Regularization.Crossings
public import LeanK6.LinkInvariants.Embeddings.Sections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function Filter Topology

theorem nearest (n : ℕ) (t : ℝ) (k : ℤ) : |offset n t| ≤ |n * t - k| := by
  have h := offset_bound n t
  unfold offset at h ⊢
  rcases lt_trichotomy k (center n t) with hl | rfl | hr
  · have he : (k : ℝ) + 1 ≤ center n t := by exact_mod_cast (show k + 1 ≤ center n t from hl)
    exact h.trans (le_trans (by linarith [(abs_le.mp h).1]) (le_abs_self _))
  · exact le_rfl
  · have he : (center n t : ℝ) + 1 ≤ k := by exact_mod_cast (show center n t + 1 ≤ k from hr)
    exact h.trans (le_trans (by linarith [(abs_le.mp h).2]) (neg_le_abs _))

theorem middle_of_far (n : ℕ) {t ε : ℝ} (h : ε < |offset n t|) :
    Int.fract (n * t) ∈ Ioo ε (1 - ε) := by
  have hl := lt_of_lt_of_le h (nearest n t (cell n t))
  have hr := lt_of_lt_of_le h (nearest n t (cell n t + 1))
  have he : n * t - cell n t = Int.fract (n * t) := rfl
  rw [he, abs_of_nonneg (Int.fract_nonneg _)] at hl
  rw [Int.cast_add, Int.cast_one, ← sub_sub, he, abs_of_neg (sub_neg.mpr (Int.fract_lt_one _))] at hr
  exact ⟨hl, by linarith⟩

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3}
  {ε s t u : ℝ} {i j k : C}

def branch (n : ℕ) [NeZero n] (i : C) (t : ℝ) : Vertex C n :=
  (i, vertexIndex n (cell n t))

theorem branch_point (v : C → Fin n → E3) (i : C) (t : ℝ) :
    point v (branch n i t) (Int.fract (n * t)) = polygonFin (v i) t := by
  simp [point, branch, cell, polygonFin, polygon, interpolate, repeatVertices, index_succ]

theorem Crossing.symm {f : C → ℝ → E3} (h : Crossing f i j s t) : Crossing f j i t s :=
  ⟨h.1.symm, h.2.symm⟩

theorem Crossing.height {f : C → ℝ → E3} (h : Crossing f i j s t) :
    f i s 1 = f j t 1 := congrFun h.2 1

theorem Crossing.depth {f : C → ℝ → E3} (h : Crossing f i j s t) (hf : Embedded f) :
    f i s 2 ≠ f j t 2 := by
  intro he
  apply h.1
  apply hf i j s t
  ext a
  fin_cases a
  · exact congrFun h.2 0
  · exact congrFun h.2 1
  · exact he

namespace Rounding

variable (h : Rounding v ε)

include h

theorem middle (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    Int.fract (n * s) ∈ Ioo ε (1 - ε) :=
  middle_of_far n (h.far ⟨h.width.1.le,le_rfl⟩ hc.1 hc.2)

theorem position (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    point v (branch n i s) (Int.fract (n * s)) = curve (v i) ε s :=
  (branch_point v i s).trans (h.straight (h.crossing_iff.mp hc)).1.eq_of_nhds.symm

theorem height (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    AtHeight v (branch n i s) (curve (v i) ε s 1) (Int.fract (n * s)) := by
  have hm := h.middle hc
  exact ⟨⟨h.width.1.trans hm.1, hm.2.trans (sub_lt_self _ h.width.1)⟩, by rw [h.position hc]⟩

theorem different_branches (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    branch n i s ≠ branch n j t := by
  intro he
  have ha := h.height hc
  have hb := h.height hc.symm
  have hy : curve (v i) ε s 1 = curve (v j) ε t 1 := hc.height
  have hu := ha.parameter h.polygon
  rw [he, hy, ← hb.parameter h.polygon] at hu
  apply hc.1
  apply h.embedded i j s t
  dsimp only
  rw [← h.position hc, ← h.position hc.symm, he, hu]

theorem hit (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    Hit (cycle C n) (xCoord v) (yCoord v) (branch n i s) (branch n j t) (curve (v i) ε s 1) := by
  have hy : curve (v i) ε s 1 = curve (v j) ε t 1 := hc.height
  apply h.polygon.hit_iff.mpr
  refine ⟨h.different_branches hc, _, _, h.height hc, hy.symm ▸ h.height hc.symm, ?_⟩
  rw [h.position hc, h.position hc.symm]
  exact congrFun hc.2 0

theorem direction (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    deriv (curve (v i) ε) s = velocity (v i) (branch n i s).2 :=
  curve_line_deriv _ h.width (cell n s) (Ioo_subset_Icc_self (h.middle hc))

theorem transverse (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    detXY (deriv (curve (v i) ε) s) (deriv (curve (v j) ε) t) ≠ 0 := by
  rw [h.direction hc, h.direction hc.symm, velocity, velocity, detXY_smul]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply mul_ne_zero (mul_ne_zero hn hn)
  intro he
  apply (h.hit hc).slopes h.polygon.regular h.polygon.short
  have hne (a : Vertex C n) := sub_ne_zero.mpr (h.polygon.diff a).symm
  apply (div_eq_div_iff (hne _) (hne _)).mpr
  have e := sub_eq_zero.mp he
  rw [mul_comm ((edgeVector (v i) (branch n i s).2) 1)] at e
  exact e

theorem projected_independent (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    LinearIndependent ℝ ![plane (deriv (curve (v i) ε) s), plane (deriv (curve (v j) ε) t)] :=
  plane_independent (h.transverse hc)

theorem no_triple (hc : Crossing (fun i => curve (v i) ε) i j s t)
    (hd : Crossing (fun i => curve (v i) ε) i k s u) :
    j = k ∧ ∃ a : ℤ, t = u + a := by
  by_contra he
  have hj : Crossing (fun i => curve (v i) ε) j k t u := ⟨he, hc.2.symm.trans hd.2⟩
  rcases (h.hit hc).unique (h.hit hd) h.polygon.regular h.polygon.short with hp | hp
  · exact h.different_branches hj hp.2
  · exact h.different_branches hd hp.1

theorem same_crossing (hc : Crossing (fun i => curve (v i) ε) i j s t) :
    curve (v i) ε s = polygonFin (v i) s ∧
    deriv (curve (v i) ε) s = deriv (polygonFin (v i)) s ∧
    curve (v j) ε t = polygonFin (v j) t ∧
    deriv (curve (v j) ε) t = deriv (polygonFin (v j)) t ∧
    curve (v i) ε s 2 ≠ curve (v j) ε t 2 := by
  obtain ⟨a,b⟩ := h.straight (h.crossing_iff.mp hc)
  exact ⟨a.eq_of_nhds, a.deriv_eq, b.eq_of_nhds, b.deriv_eq, hc.depth h.embedded⟩

def link : C1Link C E3 where
  curve i := Regularization.curve (v i) ε
  periodic _ := periodic_curve _ _
  smooth _ := curve_smooth _ h.width
  immersed i t := ((h.regular i).nonvertical t).ne_zero
  embedded := h.embedded

end Rounding
end LeanK6.Divisibility.Regularization
