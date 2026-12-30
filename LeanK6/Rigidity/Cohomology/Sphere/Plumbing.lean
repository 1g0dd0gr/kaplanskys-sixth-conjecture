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

public import LeanK6.Rigidity.Cohomology.Sphere.StableTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Component coordinates and node smoothing for the stable Taylor tree (§4.6)

The center of a vertex is its common jet *before* the splitting coefficient.
For each of the original labels the local coordinate uses the finite chart
inside the vertex and the reciprocal chart outside it. All vertices and
labels share a common analytic disk. On an internal edge the change of
center is a polynomial, and the smoothing exponent is the full depth gap.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData

open Filter Metric
open scoped Classical Topology

variable {J : Type} {z : J → ℂ → ℂ}

/-! ## Splitting a finite jet without dividing at the origin -/

private theorem jet_split {m n : ℕ} (a : ℕ → ℂ) (h : m ≤ n) (t : ℂ) :
    jet n a t = jet m a t + t ^ m * jet (n - m) (fun k => a (m + k)) t := by
  have e := Finset.sum_range_add (fun k => a k * t ^ k) m (n - m)
  rw [Nat.add_sub_of_le h] at e
  unfold jet
  rw [e, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add, mul_left_comm]

private theorem jet_at_zero {n : ℕ} (a : ℕ → ℂ) (hn : 0 < n) :
    jet n a 0 = a 0 := by
  unfold jet
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp
  · intro k _ hk
    simp [zero_pow hk]

private theorem jet_analytic (n : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    AnalyticAt ℂ (jet n a) t := by
  unfold jet
  apply Finset.analyticAt_fun_sum
  intro k _
  exact analyticAt_const.mul (analyticAt_id.pow _)

variable (T : ExpansionData z)

/-- The finite tail starting at order d, including the given analytic remainder. -/
def shiftedTaylor (i : J) (d : ℕ) (t : ℂ) : ℂ :=
  jet (T.degree + 1 - d) (fun k => T.coeff i (d + k)) t +
    t ^ (T.degree + 1 - d) * T.remainder i t

private theorem shiftedTaylor_analytic (i : J) (d : ℕ) :
    AnalyticAt ℂ (T.shiftedTaylor i d) 0 :=
  (jet_analytic _ _ _).add ((analyticAt_id.pow _).mul (T.regular i).1)

private theorem shiftedTaylor_zero (i : J) {d : ℕ} (hd : d ≤ T.degree) :
    T.shiftedTaylor i d 0 = T.coeff i d := by
  have hp := Nat.sub_pos_of_lt (Nat.lt_succ_of_le hd)
  rw [shiftedTaylor, jet_at_zero _ hp, Nat.add_zero, zero_pow hp.ne', zero_mul, add_zero]

private theorem shiftedTaylor_factor (i : J) {d : ℕ} (hd : d ≤ T.degree)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) T.radius) :
    z i t = jet d (T.coeff i) t + t ^ d * T.shiftedTaylor i d t := by
  have h := hd.trans (Nat.le_succ _)
  rw [(T.formula i t ht).2, jet_split (T.coeff i) h, shiftedTaylor, mul_add,
    ← mul_assoc (t ^ d) (t ^ (T.degree + 1 - d)), ← pow_add, Nat.add_sub_of_le h,
    add_assoc]

/-! ## Centers and the two local coordinates -/

variable [Fintype J] {T} {C D P : Finset J} {i j : J} {t : ℂ}

/-- The common jet at an active vertex. -/
def Active.center (hC : T.Active C) : ℂ → ℂ :=
  jet (T.splitDepth C) (T.coeff (Classical.choose hC.nonempty))

/-- Every representative of C gives the same entire polynomial. -/
theorem Active.center_eq (hC : T.Active C) (hi : i ∈ C) :
    hC.center = jet (T.splitDepth C) (T.coeff i) := by
  have hm : i ∈ T.branch (T.splitDepth C) (Classical.choose hC.nonempty) := by
    rw [hC.branch_splitDepth (Classical.choose_spec hC.nonempty)]
    exact hi
  funext t
  unfold Active.center jet
  apply Finset.sum_congr rfl
  intro k hk
  rw [T.branch_mem.mp hm k (Finset.mem_range.mp hk)]

theorem Active.center_analyticAt (hC : T.Active C) (t : ℂ) :
    AnalyticAt ℂ hC.center t :=
  jet_analytic _ _ _

/-- Coordinate of a *label* on the component. For a label outside the vertex
this is the coordinate in the chart at infinity. -/
def Active.coord (hC : T.Active C) (i : J) (t : ℂ) : ℂ :=
  if i ∈ C then T.shiftedTaylor i (T.splitDepth C) t
  else t ^ T.splitDepth C / (z i t - hC.center t)

theorem Active.coord_inside (hC : T.Active C) (hi : i ∈ C)
    (ht : t ∈ ball (0 : ℂ) T.radius) (ht0 : t ≠ 0) :
    hC.coord i t = (z i t - hC.center t) / t ^ T.splitDepth C := by
  rw [Active.coord, ite_eq_left hi, hC.center_eq hi, T.shiftedTaylor_factor i hC.splitDepth_le ht,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ ht0)]

theorem Active.coord_inside_zero (hC : T.Active C) (hi : i ∈ C) :
    hC.coord i 0 = T.coeff i (T.splitDepth C) := by
  rw [Active.coord, ite_eq_left hi, T.shiftedTaylor_zero i hC.splitDepth_le]

theorem Active.coord_outside (hC : T.Active C) (hj : j ∉ C) (t : ℂ) :
    hC.coord j t = t ^ T.splitDepth C / (z j t - hC.center t) :=
  ite_eq_right hj

/-- The first difference is strictly before the split. In particular the
denominator is a monomial times an analytic unit, even for a repeated prefix. -/
theorem Active.outside_factor (hC : T.Active C) (hi : i ∈ C) (hj : j ∉ C) :
    ∃ n < T.splitDepth C, T.same n i j ∧ T.coeff i n ≠ T.coeff j n ∧
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = T.coeff j n - T.coeff i n ∧ u 0 ≠ 0 ∧
        ∀ t ∈ ball (0 : ℂ) T.radius, z j t - hC.center t = t ^ n * u t := by
  obtain ⟨n, hn, hne, he⟩ := T.first i j (fun e => hj (e ▸ hi))
  have hnd : n < T.splitDepth C := by
    by_contra! hd
    apply hj
    rw [← hC.branch_splitDepth hi]
    exact T.branch_mem.mpr (fun k hk => he k (hk.trans_le hd))
  let a := fun k => T.coeff i (n + k)
  let u := fun t => T.shiftedTaylor j n t - jet (T.splitDepth C - n) a t
  have hu : AnalyticAt ℂ u 0 :=
    (T.shiftedTaylor_analytic j n).sub (jet_analytic _ _ _)
  have hu0 : u 0 = T.coeff j n - T.coeff i n := by
    unfold u
    rw [T.shiftedTaylor_zero j hn, jet_at_zero a (Nat.sub_pos_of_lt hnd)]
    simp only [a, Nat.add_zero]
  refine ⟨n, hnd, he, hne, u, hu, hu0, ?_, ?_⟩
  · rw [hu0]
    exact sub_ne_zero.mpr (Ne.symm hne)
  intro t ht
  have ep : jet n (T.coeff j) t = jet n (T.coeff i) t := by
    unfold jet
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k (Finset.mem_range.mp hk)]
  unfold u a
  rw [T.shiftedTaylor_factor j hn ht, hC.center_eq hi, jet_split (T.coeff i) hnd.le,
    ep, add_sub_add_left_eq_sub, mul_sub]

/-- The reciprocal is analytic at zero. Its original denominator does not vanish on a
sufficiently small punctured disk. -/
theorem Active.reciprocal_extension (hC : T.Active C) (hj : j ∉ C) :
    AnalyticAt ℂ (fun t => t ^ T.splitDepth C / (z j t - hC.center t)) 0 ∧
    hC.coord j 0 = 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), z j t ≠ hC.center t := by
  obtain ⟨i, hi⟩ := hC.nonempty
  obtain ⟨n, hnd, _, _, u, hu, _, hu0, hf⟩ := hC.outside_factor hi hj
  have hd := (Nat.zero_lt_of_lt hnd).ne'
  have hp := (Nat.sub_pos_of_lt hnd).ne'
  refine ⟨?_, ?_, ?_⟩
  · have ha : AnalyticAt ℂ (fun t : ℂ => t ^ (T.splitDepth C - n) / u t) 0 :=
      (analyticAt_id.pow _).div hu hu0
    apply ha.congr
    filter_upwards [ball_mem_nhds (0 : ℂ) T.radius_pos] with t ht
    by_cases ht0 : t = 0
    · subst t
      simp only [zero_pow hp, zero_pow hd, zero_div]
    have hpow : t ^ T.splitDepth C = t ^ n * t ^ (T.splitDepth C - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnd.le]
    rw [hf t ht, hpow, mul_div_mul_left _ _ (pow_ne_zero n ht0)]
  · rw [hC.coord_outside hj, zero_pow hd, zero_div]
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) T.radius_pos,
      hu.continuousAt.eventually_ne hu0] with t ht hne
    intro ht0
    apply sub_ne_zero.mp
    rw [hf t ht]
    exact mul_ne_zero (pow_ne_zero n (show t ≠ 0 from ht0)) hne

theorem Active.coord_analyticAt (hC : T.Active C) (i : J) :
    AnalyticAt ℂ (hC.coord i) 0 := by
  by_cases hi : i ∈ C
  · have e : hC.coord i = T.shiftedTaylor i (T.splitDepth C) := funext fun _ => ite_eq_left hi
    rw [e]
    exact T.shiftedTaylor_analytic _ _
  rw [funext (hC.coord_outside hi)]
  exact (hC.reciprocal_extension hi).1

/-- The special position in the finite chart is exactly the child label,
also when the child is a singleton. -/
theorem Parent.coord_zero (h : T.Parent P C) (hi : i ∈ C) :
    h.active.coord i 0 = h.childCoeff :=
  (h.active.coord_inside_zero (h.subset hi)).trans (h.childCoeff_eq hi).symm

theorem Parent.eq_iff_coord_eq (h : T.Parent P C) (h' : T.Parent P D)
    (hi : i ∈ C) (hj : j ∈ D) :
    C = D ↔ h.active.coord i 0 = h.active.coord j 0 := by
  rw [h.active.coord_inside_zero (h.subset hi), h.active.coord_inside_zero (h'.subset hj)]
  exact h.eq_iff_coeff_eq h' hi hj

theorem Active.child_eq_iff_coord_eq (hC : T.Active C) (hi : i ∈ C) (hj : j ∈ C) :
    T.branch (T.splitDepth C + 1) i = T.branch (T.splitDepth C + 1) j ↔
      hC.coord i 0 = hC.coord j 0 := by
  rw [hC.coord_inside_zero hi, hC.coord_inside_zero hj]
  exact hC.child_eq_iff_coeff_eq hi hj

/-- One disk works simultaneously for all active components and all original
labels. The coordinate values at zero refer to their respective charts. -/
theorem component_disk (T : ExpansionData z) :
    ∃ r : ℝ, 0 < r ∧ r ≤ T.radius ∧
      ∀ C (hC : T.Active C) (i : J),
        AnalyticOnNhd ℂ (hC.coord i) (ball (0 : ℂ) r) ∧
        (i ∈ C → hC.coord i 0 = T.coeff i (T.splitDepth C) ∧
          ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
            hC.coord i t = (z i t - hC.center t) / t ^ T.splitDepth C) ∧
        (i ∉ C → hC.coord i 0 = 0 ∧
          ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 → z i t ≠ hC.center t ∧
            hC.coord i t = t ^ T.splitDepth C / (z i t - hC.center t)) := by
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ C (hC : T.Active C) (i : J),
      AnalyticAt ℂ (hC.coord i) t ∧ (i ∉ C → t ≠ 0 → z i t ≠ hC.center t) := by
    refine Filter.eventually_all.mpr fun C => Filter.eventually_all.mpr fun hC =>
      Filter.eventually_all.mpr fun i => ?_
    apply (hC.coord_analyticAt i).eventually_analyticAt.and
    by_cases hi : i ∈ C
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    exact (eventually_nhdsWithin_iff.mp (hC.reciprocal_extension hi).2.2).mono
      fun _ h _ ht => h ht
  obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨min s T.radius, lt_min hs T.radius_pos, min_le_right _ _, ?_⟩
  intro C hC i
  refine ⟨fun t ht => (h (ball_subset_ball (min_le_left _ _) ht) C hC i).1,
    fun hi => ⟨hC.coord_inside_zero hi, fun _ ht ht0 =>
      hC.coord_inside hi (ball_subset_ball (min_le_right _ _) ht) ht0⟩,
    fun hi => ⟨(hC.reciprocal_extension hi).2.1, fun t ht ht0 => ?_⟩⟩
  exact ⟨(h (ball_subset_ball (min_le_left _ _) ht) C hC i).2 hi ht0,
    hC.coord_outside hi t⟩

/-! ## The exact change of coordinates along an internal edge -/

/-- The block of coefficients from the parent split up to, but excluding,
the child split. Its length counts all levels of the contracted edge. -/
def Parent.offset (h : T.Parent P C) : ℂ → ℂ :=
  jet (T.splitDepth C - T.splitDepth P)
    (fun k => T.coeff (Classical.choose h.nonempty) (T.splitDepth P + k))

theorem Parent.offset_analyticAt (h : T.Parent P C) (t : ℂ) :
    AnalyticAt ℂ h.offset t :=
  jet_analytic _ _ _

theorem Parent.offset_zero (h : T.Parent P C) (hC : T.Active C) :
    h.offset 0 = h.childCoeff := by
  rw [Parent.offset, jet_at_zero _ (h.edgeLength_pos hC), Nat.add_zero]
  rfl

/-- The undivided identity holds on the entire parameter line. -/
theorem Parent.center_eq (h : T.Parent P C) (hC : T.Active C) (t : ℂ) :
    hC.center t = h.active.center t + t ^ T.splitDepth P * h.offset t := by
  have hi := Classical.choose_spec h.nonempty
  rw [hC.center_eq hi, h.active.center_eq (h.subset hi)]
  exact jet_split _ (h.depth_lt hC).le t

theorem Parent.offset_eq (h : T.Parent P C) (hC : T.Active C) (ht : t ≠ 0) :
    h.offset t = (hC.center t - h.active.center t) / t ^ T.splitDepth P := by
  rw [h.center_eq hC, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

/-- The forward change is valid even at the child center. -/
theorem Parent.affine (h : T.Parent P C) (hC : T.Active C) (ht : t ≠ 0) (x : ℂ) :
    (x - h.active.center t) / t ^ T.splitDepth P =
      h.offset t + t ^ (T.splitDepth C - T.splitDepth P) *
        ((x - hC.center t) / t ^ T.splitDepth C) := by
  have e : x - h.active.center t =
      t ^ T.splitDepth P * h.offset t + (x - hC.center t) := by
    rw [h.center_eq hC]
    ring
  have ep : t ^ T.splitDepth C =
      t ^ (T.splitDepth C - T.splitDepth P) * t ^ T.splitDepth P := by
    rw [← pow_add, Nat.sub_add_cancel (h.depth_lt hC).le]
  rw [e, add_div, mul_div_cancel_left₀ _ (pow_ne_zero _ ht), ep, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

/-- In the two node charts the smoothing parameter is the full power of t. -/
theorem Parent.smoothing (h : T.Parent P C) (hC : T.Active C) (ht : t ≠ 0)
    {x : ℂ} (hx : x ≠ hC.center t) :
    ((x - h.active.center t) / t ^ T.splitDepth P - h.offset t) *
      (t ^ T.splitDepth C / (x - hC.center t)) =
        t ^ (T.splitDepth C - T.splitDepth P) := by
  rw [h.affine hC ht, add_sub_cancel_left, mul_assoc,
    div_mul_div_cancel₀ (pow_ne_zero _ ht), div_self (sub_ne_zero.mpr hx), mul_one]

/-- The finite coordinate sections satisfy the affine identity through the special fiber,
without requiring a mark to avoid the child center. -/
theorem Parent.coord_affine (h : T.Parent P C) (hC : T.Active C) (hi : i ∈ C)
    (ht : t ∈ ball (0 : ℂ) T.radius) :
    h.active.coord i t = h.offset t +
      t ^ (T.splitDepth C - T.splitDepth P) * hC.coord i t := by
  by_cases ht0 : t = 0
  · subst t
    rw [h.coord_zero hi, h.offset_zero hC, zero_pow (h.edgeLength_pos hC).ne',
      zero_mul, add_zero]
  rw [h.active.coord_inside (h.subset hi) ht ht0, hC.coord_inside hi ht ht0, h.affine hC ht0]

end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
