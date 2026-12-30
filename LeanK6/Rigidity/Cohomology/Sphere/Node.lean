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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigid
public import LeanK6.Rigidity.Cohomology.Sphere.MeromorphicRatio
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A prescribed one-node framed smoothing (§4.6)

The parameter disk includes its boundary. Positions live in the original affine
chart, so the constant frames there give exactly the specified rigid loop.
The graph in two projective lines keeps the marks separate over zero. Its node
chart uses the reciprocal of the child coordinate, including the point at
infinity. The finite chart still contains a child mark at the centre.

The scalar formulas on the whole parameter plane serve as representatives of
germs. Only the punctured disk maps to the ordered framed configuration space.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Rotate.Node

open LeanK6.PeriodMaps.Sphere.ColoredDisk
open Filter Metric Topology
open scoped OnePoint unitInterval

/-- The closed unit disk with its centre removed. -/
abbrev Param := {t : ℂ // 0 < ‖t‖ ∧ ‖t‖ ≤ 1}

theorem param_ne (t : Param) : t.val ≠ 0 := norm_pos_iff.mp t.property.1

def rim : C(Circle, Param) where
  toFun z := ⟨z, by rw [Circle.norm_coe]; exact ⟨zero_lt_one, le_rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal

variable {m : ℕ} (S : Finset (Fin m)) (c : ℂ) {R : ℝ} (X : Cell (regions S c R))
    (w : FramedLifts.Frames m) (k : Fin m → ℤ)

/-- The affine position. Its central value forgets the child coordinate. -/
def position (t : ℂ) (i : Fin m) : ℂ :=
  if i ∈ S then c + t * (X.point i - c) else X.point i

theorem position_analytic (i : Fin m) (a : ℂ) :
    AnalyticAt ℂ (fun t => position S c X t i) a := by
  by_cases hi : i ∈ S
  · simp only [position, ite_eq_left hi]
    exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  · simp only [position, ite_eq_right hi]
    exact analyticAt_const

theorem position_continuous : Continuous (position S c X) :=
  continuous_pi fun i => continuous_iff_continuousAt.mpr fun a =>
    (position_analytic S c X i a).continuousAt

theorem inside {t : ℂ} (ht : ‖t‖ ≤ 1) {i : Fin m} (hi : i ∈ S) :
    ‖position S c X t i - c‖ < R := by
  have hx := X.property i
  rw [regions, ite_eq_left hi, mem_ball, dist_eq_norm] at hx
  rw [position, ite_eq_left hi, add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hx

theorem outside {i : Fin m} (hi : i ∉ S) : R < ‖X.point i - c‖ := by
  have hx := X.property i
  rw [regions, ite_eq_right hi] at hx
  exact hx

theorem outside_ne (hR : 0 < R) {i : Fin m} (hi : i ∉ S) : X.point i ≠ c :=
  sub_ne_zero.mp (norm_pos_iff.mp (hR.trans (outside S c X hi)))

theorem separated {t : ℂ} (ht : ‖t‖ ≤ 1) {i j : Fin m} (hi : i ∈ S) (hj : j ∉ S) :
    position S c X t i ≠ position S c X t j := by
  intro e
  have h := inside S c X ht hi
  rw [e, position, ite_eq_right hj] at h
  exact (outside S c X hj).not_ge h.le

/-- Labels remain distinct for every nonzero parameter of norm at most one. -/
theorem position_injective {t : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) :
    Function.Injective (position S c X t) := by
  intro i j e
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [position, ite_eq_left hi, position, ite_eq_left hj] at e
    exact X.val.property (sub_left_inj.mp (mul_left_cancel₀ ht (add_left_cancel e)))
  · exact (separated S c X ht' hi hj e).elim
  · exact (separated S c X ht' hj hi e.symm).elim
  · rw [position, ite_eq_right hi, position, ite_eq_right hj] at e
    exact X.val.property e

def configuration : C(Param, Conf m) where
  toFun t := ⟨position S c X t, position_injective S c X (param_ne t) t.property.2⟩
  continuous_toFun := ((position_continuous S c X).comp continuous_subtypeVal).subtype_mk _

/-- The map with constant affine frames. -/
def smoothing : C(Param, FramedLifts.Ordered m) where
  toFun t := (configuration S c X t, w)
  continuous_toFun := (configuration S c X).continuous.prodMk continuous_const

theorem smoothing_apply (t : Param) (i : Fin m) :
    (smoothing S c X w t).1.val i =
      (if i ∈ S then c + t.val * (X.point i - c) else X.point i) ∧
    (smoothing S c X w t).2 i = w i := ⟨rfl, rfl⟩

theorem smoothing_rim (z : Circle) :
    smoothing S c X w (rim z) = (rotated S c z X, w) := rfl

theorem smoothing_base : smoothing S c X w (rim 1) = (X.val, w) := by
  rw [smoothing_rim, rotated_one]

/-- Restriction along the given positively oriented unit circle. -/
def boundary : Path ((X.val, w) : FramedLifts.Ordered m) (X.val, w) :=
  (positiveCircle.map ((smoothing S c X w).comp rim).continuous).cast
    (smoothing_base S c X w).symm (smoothing_base S c X w).symm

theorem boundary_eq : boundary S c X w = rigidFramed S c X w :=
  Path.ext (funext fun _ => rfl)

/-- Allow independent integral degrees, including negative degrees. -/
def affineFrame (t : ℂ) (i : Fin m) : ℂ := (w i).val * t ^ k i

theorem affineFrame_ne {t : ℂ} (ht : t ≠ 0) (i : Fin m) : affineFrame w k t i ≠ 0 :=
  mul_ne_zero (w i).property (zpow_ne_zero _ ht)

theorem affineFrame_analytic {a : ℂ} (ha : a ≠ 0) (i : Fin m) :
    AnalyticAt ℂ (fun t => affineFrame w k t i) a :=
  analyticAt_const.fun_mul (analyticAt_id.fun_zpow (n := k i) ha)

def frameFamily : C(Param, FramedLifts.Frames m) where
  toFun t i := ⟨affineFrame w k t i, affineFrame_ne w k (param_ne t) i⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact continuous_const.mul
      (continuous_subtypeVal.zpow₀ (k i) (fun t : Param => .inl (param_ne t)))

def twisted : C(Param, FramedLifts.Ordered m) where
  toFun t := (configuration S c X t, frameFamily w k t)
  continuous_toFun := (configuration S c X).continuous.prodMk (frameFamily w k).continuous

theorem twisted_zero : twisted S c X w 0 = smoothing S c X w := by
  apply ContinuousMap.ext
  intro t
  refine Prod.ext rfl (funext fun i => Subtype.ext ?_)
  change (w i).val * t.val ^ (0 : ℤ) = (w i).val
  rw [zpow_zero, mul_one]

theorem twisted_base : twisted S c X w k (rim 1) = (X.val, w) := by
  refine Prod.ext (rotated_one S c X) (funext fun i => Subtype.ext ?_)
  change (w i).val * (1 : ℂ) ^ k i = (w i).val
  rw [one_zpow, mul_one]

def twistedBoundary : Path ((X.val, w) : FramedLifts.Ordered m) (X.val, w) :=
  (positiveCircle.map ((twisted S c X w k).comp rim).continuous).cast
    (twisted_base S c X w k).symm (twisted_base S c X w k).symm

theorem twistedBoundary_apply (s : I) (i : Fin m) :
    (twistedBoundary S c X w k s).1 = rigid S c X s ∧
    ((twistedBoundary S c X w k s).2 i).val = (w i).val * (positiveCircle s : ℂ) ^ k i :=
  ⟨rfl, rfl⟩

/-! ## The two projective lines and the node chart -/

abbrev Line := OnePoint ℂ

/-- The child coordinate represented by the reciprocal chart. -/
def reciprocal (v : ℂ) : Line := if v = 0 then ∞ else ↑v⁻¹

@[simp] theorem reciprocal_zero : reciprocal 0 = ∞ := ite_eq_left rfl

theorem reciprocal_of_ne {v : ℂ} (hv : v ≠ 0) : reciprocal v = ↑v⁻¹ := ite_eq_right hv

theorem reciprocal_continuous : Continuous reciprocal := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    rw [continuousAt_iff_punctured_nhds, reciprocal_zero]
    have h : Tendsto (fun z : ℂ => (↑z⁻¹ : Line)) (𝓝[≠] 0) (𝓝 ∞) := by
      apply OnePoint.tendsto_coe_infty.comp
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz using (reciprocal_of_ne hz).symm
  · have h : ContinuousAt (fun z : ℂ => (↑z⁻¹ : Line)) v :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ hv)
    apply h.congr
    filter_upwards [continuousAt_id.eventually_ne hv] with z hz using (reciprocal_of_ne hz).symm

/-- Inversion interchanges zero and infinity on the projective line. -/
def inversion : Line ≃ₜ Line := by
  have hlim : Tendsto reciprocal (coclosedCompact ℂ) (𝓝 (↑(0 : ℂ) : Line)) := by
    rw [coclosedCompact_eq_cocompact]
    have hinv : Tendsto (fun v : ℂ => (↑v⁻¹ : Line)) (cocompact ℂ) (𝓝 ↑(0 : ℂ)) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded
    apply hinv.congr'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with v hv
      using (reciprocal_of_ne hv).symm
  let f : C(Line, Line) :=
    OnePoint.continuousMapMk ⟨reciprocal, reciprocal_continuous⟩ (↑(0 : ℂ)) hlim
  have hi : Function.Involutive f := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact reciprocal_zero
    | coe y =>
      change f (reciprocal y) = ↑y
      by_cases hy : y = 0
      · rw [hy, reciprocal_zero]
        rfl
      · rw [reciprocal_of_ne hy]
        change reciprocal y⁻¹ = ↑y
        rw [reciprocal_of_ne (inv_ne_zero hy), inv_inv]
  exact ⟨⟨f, f, hi, hi⟩, f.continuous, f.continuous⟩

/-- The (u,v) chart is open in the ambient product and contains the node. -/
def nodeChart (p : ℂ × ℂ) : Line × Line := (↑(c + p.1), reciprocal p.2)

theorem nodeChart_open : IsOpenEmbedding (nodeChart c) :=
  (OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft c).isOpenEmbedding).prodMap
    (inversion.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)

@[simp] theorem nodeChart_origin : nodeChart c (0, 0) = (↑c, ∞) := by
  simp [nodeChart]

/-- In finite coordinates the equation is x = c + t y. At y = ∞ it is
x = ∞ or t = 0, the same equation in homogeneous coordinates. -/
def fiber (t : ℂ) : Set (Line × Line) :=
  {p | p.2.elim (p.1 = ∞ ∨ t = 0) (fun y => p.1 = ↑(c + t * y))}

theorem mem_finite (t x y : ℂ) :
    ((↑x, ↑y) : Line × Line) ∈ fiber c t ↔ x = c + t * y :=
  OnePoint.coe_eq_coe

theorem mem_smooth {t : ℂ} (ht : t ≠ 0) (x : ℂ) (Y : Line) :
    ((↑x, Y) : Line × Line) ∈ fiber c t ↔ Y = ↑((x - c) / t) := by
  induction Y using OnePoint.rec with
  | infty =>
    change (↑x = (∞ : Line) ∨ t = 0) ↔ _
    simp [ht]
  | coe y =>
    rw [mem_finite, OnePoint.coe_eq_coe, eq_div_iff ht]
    constructor <;> intro h
    · rw [h, add_sub_cancel_left, mul_comm]
    · rw [mul_comm, h, add_sub_cancel]

theorem mem_central (p : Line × Line) :
    p ∈ fiber c 0 ↔ p.1 = ↑c ∨ p.2 = ∞ := by
  rcases p with ⟨x, y⟩
  induction y using OnePoint.rec with
  | infty => change (x = ∞ ∨ (0 : ℂ) = 0) ↔ _; simp
  | coe y => change x = ↑(c + 0 * y) ↔ _; simp

/-- Two copies of the projective line, meeting at precisely (c, ∞). -/
theorem central_components :
    fiber c 0 = ({↑c} : Set Line) ×ˢ Set.univ ∪ Set.univ ×ˢ ({∞} : Set Line) ∧
    (({↑c} : Set Line) ×ˢ (Set.univ : Set Line)) ∩ (Set.univ ×ˢ ({∞} : Set Line)) =
      {((↑c, ∞) : Line × Line)} := by
  constructor
  · ext p
    simp [mem_central]
  · ext p
    simp [Prod.ext_iff]

/-- The node equation on both axes and at their intersection. -/
theorem mem_node_chart (t u v : ℂ) :
    ((↑(c + u), reciprocal v) : Line × Line) ∈ fiber c t ↔ u * v = t := by
  by_cases hv : v = 0
  · subst v
    rw [reciprocal_zero]
    change ((↑(c + u) : Line) = ∞ ∨ t = 0) ↔ _
    simp [eq_comm]
  · rw [reciprocal_of_ne hv, mem_finite, add_right_inj, ← div_eq_mul_inv, eq_div_iff hv]

theorem nodeChart_preimage (t : ℂ) :
    nodeChart c ⁻¹' fiber c t = {p : ℂ × ℂ | p.1 * p.2 = t} := by
  ext p
  exact mem_node_chart c t p.1 p.2

theorem overlap {t x : ℂ} (ht : t ≠ 0) (hx : x ≠ c) :
    (x - c) / t ≠ 0 ∧ (x - c) * ((x - c) / t)⁻¹ = t := by
  refine ⟨div_ne_zero (sub_ne_zero.mpr hx) ht, ?_⟩
  rw [inv_div, mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]

/-- For t ≠ 0 the complete fiber is the graph of an affine automorphism
of the projective line. This also treats the outer point at infinity. -/
def affine (t : ℂ) (ht : t ≠ 0) : Line ≃ₜ Line :=
  ((Homeomorph.mulLeft₀ t ht).trans (Homeomorph.addLeft c)).onePointCongr

theorem mem_graph {t : ℂ} (ht : t ≠ 0) (p : Line × Line) :
    p ∈ fiber c t ↔ p.1 = affine c t ht p.2 := by
  rcases p with ⟨x, y⟩
  induction y using OnePoint.rec with
  | infty => change (x = ∞ ∨ t = 0) ↔ x = ∞; simp [ht]
  | coe y => rfl

def smoothFiber (t : ℂ) (ht : t ≠ 0) : Line ≃ₜ fiber c t where
  toFun y := ⟨(affine c t ht y, y), (mem_graph c ht _).mpr rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext ((mem_graph c ht _).mp p.property).symm rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (affine c t ht).continuous.prodMk continuous_id
  continuous_invFun := continuous_snd.comp continuous_subtypeVal

/-! ## Sections in the two charts -/

theorem child_coord {t : ℂ} (ht : t ≠ 0) {i : Fin m} (hi : i ∈ S) :
    (position S c X t i - c) / t = X.point i - c := by
  rw [position, ite_eq_left hi, add_sub_cancel_left, mul_div_cancel_left₀ _ ht]

theorem child_injective :
    Function.Injective (fun i : ↥S => X.point i.val - c) :=
  fun _ _ h => Subtype.ext (X.val.property (sub_left_inj.mp h))

theorem outer_injective :
    Function.Injective (fun i : {i : Fin m // i ∉ S} => X.point i.val) :=
  fun _ _ h => Subtype.ext (X.val.property h)

/-- The first projection is the original position. The second uses the finite
chart for child marks and the reciprocal chart for the outer marks. -/
def sectionPoint (t : ℂ) (i : Fin m) : Line × Line :=
  (↑(position S c X t i),
    if i ∈ S then ↑(X.point i - c) else reciprocal (t / (X.point i - c)))

theorem sectionPoint_continuous : Continuous (sectionPoint S c X) := by
  apply continuous_pi
  intro i
  apply Continuous.prodMk
  · exact OnePoint.continuous_coe.comp ((continuous_apply i).comp (position_continuous S c X))
  · by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact continuous_const
    · simp only [ite_eq_right hi]
      exact reciprocal_continuous.comp (continuous_id.div_const _)

theorem sectionPoint_smooth (hR : 0 < R) {t : ℂ} (ht : t ≠ 0) (i : Fin m) :
    sectionPoint S c X t i =
      (↑(position S c X t i), ↑((position S c X t i - c) / t)) := by
  refine Prod.ext rfl ?_
  change (if i ∈ S then (↑(X.point i - c) : Line) else reciprocal (t / (X.point i - c))) = _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, child_coord S c X ht hi]
  · rw [ite_eq_right hi, reciprocal_of_ne (div_ne_zero ht (sub_ne_zero.mpr (outside_ne S c X hR hi))),
      inv_div, position, ite_eq_right hi]

theorem sectionPoint_child {i : Fin m} (hi : i ∈ S) :
    sectionPoint S c X 0 i = (↑c, ↑(X.point i - c)) := by
  simp [sectionPoint, position, hi]

theorem sectionPoint_outer {i : Fin m} (hi : i ∉ S) :
    sectionPoint S c X 0 i = (↑(X.point i), ∞) := by
  simp [sectionPoint, position, hi]

theorem sectionPoint_mem (hR : 0 < R) (t : ℂ) (i : Fin m) :
    sectionPoint S c X t i ∈ fiber c t := by
  by_cases ht : t = 0
  · subst t
    rw [mem_central]
    by_cases hi : i ∈ S
    · rw [sectionPoint_child S c X hi]
      exact Or.inl rfl
    · rw [sectionPoint_outer S c X hi]
      exact Or.inr rfl
  · rw [sectionPoint_smooth S c X hR ht, mem_smooth c ht]

theorem sectionPoint_avoids_node (hR : 0 < R) (t : ℂ) (i : Fin m) :
    sectionPoint S c X t i ≠ (↑c, ∞) := by
  intro h
  by_cases hi : i ∈ S
  · have h' := congrArg Prod.snd h
    simp [sectionPoint, hi] at h'
  · have h' := congrArg Prod.fst h
    exact outside_ne S c X hR hi (OnePoint.coe_injective
      (show (↑(X.point i) : Line) = ↑c by simpa only [sectionPoint, position, ite_eq_right hi] using! h'))

theorem sectionPoint_injective {t : ℂ} (ht : ‖t‖ ≤ 1) :
    Function.Injective (sectionPoint S c X t) := by
  intro i j e
  by_cases h : t = 0
  · subst t
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [sectionPoint_child S c X hi, sectionPoint_child S c X hj] at e
      exact X.val.property (sub_left_inj.mp (OnePoint.coe_injective (congrArg Prod.snd e)))
    · rw [sectionPoint_child S c X hi, sectionPoint_outer S c X hj] at e
      exact (OnePoint.coe_ne_infty _ (congrArg Prod.snd e)).elim
    · rw [sectionPoint_outer S c X hi, sectionPoint_child S c X hj] at e
      exact (OnePoint.infty_ne_coe _ (congrArg Prod.snd e)).elim
    · rw [sectionPoint_outer S c X hi, sectionPoint_outer S c X hj] at e
      exact X.val.property (OnePoint.coe_injective (congrArg Prod.fst e))
  · exact position_injective S c X h ht (OnePoint.coe_injective (congrArg Prod.fst e))

/-! ## Coordinates and tangent vectors on the components -/

/-- Use y on the child and x on the outer component. -/
def chart (t : ℂ) (i : Fin m) (x : ℂ) : ℂ :=
  if i ∈ S then (x - c) / t else x

theorem chart_position {t : ℂ} (ht : t ≠ 0) (i : Fin m) :
    chart S c t i (position S c X t i) =
      if i ∈ S then X.point i - c else X.point i := by
  by_cases hi : i ∈ S
  · rw [chart, ite_eq_left hi, child_coord S c X ht hi, ite_eq_left hi]
  · rw [chart, ite_eq_right hi, position, ite_eq_right hi, ite_eq_right hi]

def componentFrame (t : ℂ) (i : Fin m) : ℂ :=
  if i ∈ S then t⁻¹ * affineFrame w k t i else affineFrame w k t i

/-- Compute the tangent of the framed section in the component chart. -/
theorem chart_tangent (t : Param) (i : Fin m) :
    HasDerivAt (fun z : ℂ => chart S c t i
      ((twisted S c X w k t).1.val i + z * ((twisted S c X w k t).2 i).val))
      (componentFrame S w k t i) 0 := by
  have hd : HasDerivAt (fun z : ℂ => position S c X t i + z * affineFrame w k t i)
      (affineFrame w k t i) 0 := by
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0 : ℂ)).mul_const (affineFrame w k t i)).const_add (position S c X t i))
  by_cases hi : i ∈ S
  · simp only [chart, componentFrame, ite_eq_left hi]
    rw [mul_comm t.val⁻¹, ← div_eq_mul_inv]
    exact (hd.sub_const c).div_const t.val
  · simp only [chart, componentFrame, ite_eq_right hi]
    exact hd

theorem componentFrame_zero (t : ℂ) (i : Fin m) :
    componentFrame S w 0 t i =
      if i ∈ S then t⁻¹ * (w i).val else (w i).val := by
  simp [componentFrame, affineFrame]

theorem smoothing_tangent (t : Param) (i : Fin m) :
    HasDerivAt (fun z : ℂ => chart S c t i
      ((smoothing S c X w t).1.val i + z * ((smoothing S c X w t).2 i).val))
      (if i ∈ S then t.val⁻¹ * (w i).val else (w i).val) 0 := by
  rw [← componentFrame_zero, ← twisted_zero]
  exact chart_tangent S c X w 0 t i

def degree (i : Fin m) : ℤ := if i ∈ S then k i - 1 else k i

/-- The exponent drops by exactly one on each child mark. -/
theorem componentFrame_eq {t : ℂ} (ht : t ≠ 0) (i : Fin m) :
    componentFrame S w k t i = t ^ degree S k i * (w i).val := by
  unfold componentFrame degree affineFrame
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ite_eq_left hi, zpow_sub₀ ht, zpow_one, div_eq_mul_inv]
    ac_rfl
  · rw [ite_eq_right hi, ite_eq_right hi, mul_comm]

theorem componentFrame_ne {t : ℂ} (ht : t ≠ 0) (i : Fin m) :
    componentFrame S w k t i ≠ 0 := by
  rw [componentFrame_eq S w k ht]
  exact mul_ne_zero (zpow_ne_zero _ ht) (w i).property

theorem componentFrame_analytic {a : ℂ} (ha : a ≠ 0) (i : Fin m) :
    AnalyticAt ℂ (fun t => componentFrame S w k t i) a := by
  by_cases hi : i ∈ S
  · simp only [componentFrame, ite_eq_left hi]
    exact (analyticAt_id.fun_inv ha).fun_mul (affineFrame_analytic w k ha i)
  · simp only [componentFrame, ite_eq_right hi]
    exact affineFrame_analytic w k ha i

/-- Explicit analytic unit on any disk, with no uniform shrinking needed. -/
theorem componentFrame_laurent (r : ℝ) (i : Fin m) :
    Mark.MeromorphicFrameRatio (fun t => componentFrame S w k t i) r (degree S k i)
      (fun _ => (w i).val) where
  analytic _ _ := analyticAt_const
  nonzero _ _ := (w i).property
  eq_mul _ _ ht := componentFrame_eq S w k ht i

theorem affineFrame_meromorphic (i : Fin m) :
    MeromorphicAt (fun t => affineFrame w k t i) 0 :=
  (MeromorphicAt.const (w i).val 0).fun_mul ((MeromorphicAt.id 0).fun_zpow (k i))

theorem componentFrame_meromorphic (i : Fin m) :
    MeromorphicAt (fun t => componentFrame S w k t i) 0 := by
  by_cases hi : i ∈ S
  · simp only [componentFrame, ite_eq_left hi]
    exact (MeromorphicAt.id 0).fun_inv.fun_mul (affineFrame_meromorphic w k i)
  · simp only [componentFrame, ite_eq_right hi]
    exact affineFrame_meromorphic w k i

theorem chart_meromorphic (i : Fin m) :
    MeromorphicAt (fun t => chart S c t i (position S c X t i)) 0 := by
  refine (MeromorphicAt.const (if i ∈ S then X.point i - c else X.point i) 0).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (chart_position S c X ht i).symm

/-! ## Rational expressions on the framed family -/

/-- Closure under arbitrary multivariate polynomials, with no finiteness
requirement on the ambient type of variables. -/
theorem meromorphic_eval {ι : Type*} {Z : ℂ → ι → ℂ}
    (hZ : ∀ i, MeromorphicAt (fun t => Z t i) 0) (P : MvPolynomial ι ℂ) :
    MeromorphicAt (fun t => MvPolynomial.eval (Z t) P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact MeromorphicAt.const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (hZ i)

/-- The scalar representatives use total division in the field. Cross-multiplication
requires a nonzero denominator. -/
theorem meromorphic_ratio {ι : Type*} {Z : ℂ → ι → ℂ}
    (hZ : ∀ i, MeromorphicAt (fun t => Z t i) 0) (P Q : MvPolynomial ι ℂ) :
    MeromorphicAt (fun t => MvPolynomial.eval (Z t) P / MvPolynomial.eval (Z t) Q) 0 :=
  (meromorphic_eval hZ P).fun_div (meromorphic_eval hZ Q)

theorem meromorphic_of_cross_mul {ι : Type*} {Z : ℂ → ι → ℂ}
    (hZ : ∀ i, MeromorphicAt (fun t => Z t i) 0) (P Q : MvPolynomial ι ℂ) {g : ℂ → ℂ}
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (Z t) Q ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t * MvPolynomial.eval (Z t) Q = MvPolynomial.eval (Z t) P) :
    MeromorphicAt g 0 := by
  apply (meromorphic_ratio hZ P Q).congr
  filter_upwards [hne, he] with t ht h using ((eq_div_iff ht).mpr h).symm

/-- The inverse chart v is indexed by the marks in its domain, which excludes y = 0. -/
inductive Slot where
  | parameter
  | x (i : Fin m)
  | u (i : Fin m)
  | y (i : Fin m)
  | v (i : Fin m) (hi : X.point i ≠ c)
  | component (i : Fin m)
  | frame (i : Fin m)
  | tangent (i : Fin m)

def values (t : ℂ) : Slot S c X → ℂ
  | .parameter => t
  | .x i => position S c X t i
  | .u i => position S c X t i - c
  | .y i => (position S c X t i - c) / t
  | .v i _ => ((position S c X t i - c) / t)⁻¹
  | .component i => chart S c t i (position S c X t i)
  | .frame i => affineFrame w k t i
  | .tangent i => componentFrame S w k t i

theorem values_overlap {t : ℂ} (ht : t ≠ 0) (i : Fin m) (hi : X.point i ≠ c) :
    values S c X w k t (.y i) ≠ 0 ∧
    values S c X w k t (.u i) * values S c X w k t (.v i hi) = t := by
  apply overlap c (x := position S c X t i) ht
  by_cases h : i ∈ S
  · apply sub_ne_zero.mp
    rw [position, ite_eq_left h, add_sub_cancel_left]
    exact mul_ne_zero ht (sub_ne_zero.mpr hi)
  · rw [position, ite_eq_right h]
    exact hi

theorem values_meromorphic (j : Slot S c X) :
    MeromorphicAt (fun t => values S c X w k t j) 0 := by
  have hu (i : Fin m) : MeromorphicAt (fun t => position S c X t i - c) 0 :=
    (position_analytic S c X i 0).meromorphicAt.fun_sub (.const c 0)
  cases j with
  | parameter => exact MeromorphicAt.id 0
  | x i => exact (position_analytic S c X i 0).meromorphicAt
  | u i => exact hu i
  | y i => exact (hu i).fun_div (.id 0)
  | v i _ => exact ((hu i).fun_div (.id 0)).fun_inv
  | component i => exact chart_meromorphic S c X i
  | frame i => exact affineFrame_meromorphic w k i
  | tangent i => exact componentFrame_meromorphic S w k i

theorem ratio_meromorphic (P Q : MvPolynomial (Slot S c X) ℂ) :
    MeromorphicAt (fun t => MvPolynomial.eval (values S c X w k t) P /
      MvPolynomial.eval (values S c X w k t) Q) 0 :=
  meromorphic_ratio (values_meromorphic S c X w k) P Q

/-- The equations on a small punctured subdisk leave the value at zero arbitrary. The
denominator may have a zero or a pole there. -/
theorem rational_germ (P Q : MvPolynomial (Slot S c X) ℂ) {g : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t : Param, ‖t.val‖ < ρ →
      MvPolynomial.eval (values S c X w k t) Q ≠ 0 ∧
      g t * MvPolynomial.eval (values S c X w k t) Q =
        MvPolynomial.eval (values S c X w k t) P) :
    MeromorphicAt g 0 := by
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      MvPolynomial.eval (values S c X w k t) Q ≠ 0 ∧
      g t * MvPolynomial.eval (values S c X w k t) Q =
        MvPolynomial.eval (values S c X w k t) P := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hρ zero_lt_one)] with t ht ht0
    obtain ⟨hρ', h1⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp ht)
    exact h ⟨t, norm_pos_iff.mpr ht0, h1.le⟩ hρ'
  exact meromorphic_of_cross_mul (values_meromorphic S c X w k) P Q
    (he.mono fun _ ht => ht.1) (he.mono fun _ ht => ht.2)

/-- The ordered framed family and a continuous system of marked sections of
the two-line model. The first equation on each punctured fiber is in the
original affine coordinate. The tangent is computed in the component chart.
No lower bound on either component's number of marks is required. -/
theorem one_node_smoothing (hR : 0 < R) :
    ∃ (F : C(Param, FramedLifts.Ordered m)) (M : C(ℂ, Fin m → Line × Line)),
      (∀ t : Param, (F t).1.val = position S c X t ∧ (F t).2 = w) ∧
      (∀ s : I, F (rim (positiveCircle s)) = rigidFramed S c X w s) ∧
      (∀ (t : Param) i, M t i = (↑((F t).1.val i), ↑(((F t).1.val i - c) / t.val))) ∧
      (∀ t : ℂ, ‖t‖ ≤ 1 → Function.Injective (M t) ∧
        ∀ i, M t i ∈ fiber c t ∧ M t i ≠ (↑c, ∞)) ∧
      (∀ i, M 0 i = if i ∈ S then (↑c, ↑(X.point i - c)) else (↑(X.point i), ∞)) ∧
      (∀ (t : Param) i, componentFrame S w 0 t i ≠ 0 ∧
        HasDerivAt (fun z : ℂ => chart S c t i ((F t).1.val i + z * ((F t).2 i).val))
          (componentFrame S w 0 t i) 0) := by
  refine ⟨smoothing S c X w, ⟨sectionPoint S c X, sectionPoint_continuous S c X⟩,
    fun _ => ⟨rfl, rfl⟩, fun s => congrArg (fun γ => γ s) (boundary_eq S c X w),
    fun t i => sectionPoint_smooth S c X hR (param_ne t) i,
    fun t ht => ⟨sectionPoint_injective S c X ht, fun i =>
      ⟨sectionPoint_mem S c X hR t i, sectionPoint_avoids_node S c X hR t i⟩⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact sectionPoint_child S c X hi
    · rw [ite_eq_right hi]
      exact sectionPoint_outer S c X hi
  · intro t i
    refine ⟨componentFrame_ne S w 0 (param_ne t) i, ?_⟩
    rw [componentFrame_zero]
    exact smoothing_tangent S c X w t i

end LeanK6.PeriodMaps.Sphere.Geo.Rotate.Node
end
