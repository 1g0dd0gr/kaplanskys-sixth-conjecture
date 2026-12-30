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

public import Mathlib.RingTheory.Valuation.Quotient
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
# The bounded-sequence field in §5

The ultralimit of the multiplicative norms defines a valuation on the ring of bounded
sequences. Its support consists of sequences whose norms converge to zero along the
ultrafilter. Taking the quotient by this ideal gives a valued field extension.
-/

noncomputable section
namespace LeanK6.Ultra
open Filter Topology
open scoped NNReal

variable (K : Type*) [NormedField K]

/-- The fixed free ultrafilter on the natural numbers. -/
abbrev U : Filter ℕ := (hyperfilter ℕ).toFilter

/-- Sequences bounded on a member of U. No condition is imposed on the
exceptional set. -/
def bounded : Subring (ℕ → K) where
  carrier := {x | ∃ r : ℝ≥0, ∀ᶠ i in U, ‖x i‖₊ ≤ r}
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp⟩
  one_mem' := ⟨1, Eventually.of_forall fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨r, hx⟩ ⟨s, hy⟩
    refine ⟨r+s, ?_⟩
    filter_upwards [hx, hy] with i hi hj
    exact (nnNorm_add_le _ _).trans (add_le_add hi hj)
  mul_mem' := by
    rintro x y ⟨r, hx⟩ ⟨s, hy⟩
    refine ⟨r*s, ?_⟩
    filter_upwards [hx, hy] with i hi hj
    rw [Pi.mul_apply, nnNorm_mul]
    exact mul_le_mul' hi hj
  neg_mem' := by
    rintro x ⟨r, hx⟩
    refine ⟨r, ?_⟩
    filter_upwards [hx] with i hi
    simpa using hi

variable {K}

theorem eventually_bounded (x : bounded K) :
    ∃ r : ℝ≥0, ∀ᶠ i in U, ‖x.val i‖₊ ≤ r := x.property

/-- Evaluation at one coordinate, before taking the quotient. -/
def atIndex (i : ℕ) : bounded K →+* K :=
  (Pi.evalRingHom (fun _ : ℕ => K) i).comp (bounded K).subtype

theorem atIndex_apply (i : ℕ) (x : bounded K) : atIndex i x = x.val i := rfl

/-- The ultralimit of the nonnegative norm exists by compactness. -/
def limit (x : bounded K) : ℝ≥0 := limUnder U (fun i => ‖x.val i‖₊)

theorem tendsto_limit (x : bounded K) : Tendsto (fun i => ‖x.val i‖₊) U (𝓝 (limit x)) := by
  obtain ⟨r, hr⟩ := eventually_bounded x
  have hm : Set.Icc 0 r ∈ Ultrafilter.map (fun i => ‖x.val i‖₊) (hyperfilter ℕ) := by
    rw [Ultrafilter.mem_map]
    exact hr.mono fun i hi => ⟨zero_le, hi⟩
  obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht : Tendsto (fun i => ‖x.val i‖₊) U (𝓝 y) := hy
  rwa [limit, ht.limUnder_eq]

variable (K) [IsUltrametricDist K]

/-- Termwise multiplication and the strong triangle inequality pass to limits and give a
multiplicative valuation on the sequence ring. -/
def sequenceValue : Valuation (bounded K) ℝ≥0 where
  toFun := limit
  map_zero' := by
    exact (show Tendsto (fun i => ‖(0 : bounded K).val i‖₊) U (𝓝 0) by
      simp).limUnder_eq
  map_one' := by
    exact (show Tendsto (fun i => ‖(1 : bounded K).val i‖₊) U (𝓝 1) by
      simp).limUnder_eq
  map_mul' x y := by
    refine tendsto_nhds_unique (tendsto_limit (x * y)) ?_
    simpa only [Subring.coe_mul, Pi.mul_apply, nnNorm_mul] using
      (tendsto_limit x).mul (tendsto_limit y)
  map_add_le_max' x y := by
    apply le_of_tendsto_of_tendsto (tendsto_limit (x+y)) ((tendsto_limit x).max (tendsto_limit y))
    exact Eventually.of_forall fun i => IsUltrametricDist.nnNorm_add_le_max (x.val i) (y.val i)

/-- The ideal consists precisely of sequences whose norm tends to zero. -/
def small : Ideal (bounded K) := (sequenceValue K).supp

variable {K}

theorem mem_small_iff (x : bounded K) : x ∈ small K ↔ limit x = 0 := Iff.rfl

theorem mem_small_of_eventually_zero (x : bounded K) (h : ∀ᶠ i in U, x.val i = 0) :
    x ∈ small K := by
  apply (mem_small_iff x).mpr
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]

/-- An inverse outside the ideal can be taken termwise, since the norms
are then bounded away from zero on a member of U. -/
theorem inverse_mod_small (x : bounded K) (hx : x ∉ small K) :
    ∃ y : bounded K, 1 - y * x ∈ small K := by
  have hpos : 0 < limit x := pos_iff_ne_zero.mpr (mt (mem_small_iff x).mpr hx)
  have hne : ∀ᶠ i in U, x.val i ≠ 0 := by
    filter_upwards [(tendsto_limit x).eventually (lt_mem_nhds hpos)] with i hi
    exact nnNorm_pos.mp hi
  have hb : (fun i => (x.val i)⁻¹) ∈ bounded K := by
    refine ⟨(limit x)⁻¹ + 1, ?_⟩
    have hi := (tendsto_limit x).inv₀ hpos.ne'
    filter_upwards [hi.eventually (gt_mem_nhds (lt_add_one _))] with i hi'
    rw [nnNorm_inv]
    exact le_of_lt hi'
  let y : bounded K := ⟨_, hb⟩
  refine ⟨y, mem_small_of_eventually_zero _ ?_⟩
  filter_upwards [hne] with i hi
  change 1 - (x.val i)⁻¹ * x.val i = 0
  rw [inv_mul_cancel₀ hi, sub_self]

variable (K)

instance small_maximal : (small K).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · rw [small, Valuation.mem_supp_iff, Valuation.map_one]
    exact one_ne_zero
  · intro J x hJ hx h
    obtain ⟨y, hy⟩ := inverse_mod_small x hx
    exact (sub_add_cancel 1 (y*x)) ▸ J.add_mem (hJ hy) (J.mul_mem_left y h)

/-- The field obtained by quotienting the sequence ring by the ideal of sequences tending
to zero along the ultrafilter. -/
def Extension := (bounded K) ⧸ (small K)

instance extensionField : Field (Extension K) := Ideal.Quotient.field (small K)

/-- Passage to a class. Ring calculations can first be made on bounded
representatives. -/
def reduce : bounded K →+* Extension K := Ideal.Quotient.mk (small K)

/-- The nonarchimedean valuation on the quotient. -/
def value : Valuation (Extension K) ℝ≥0 :=
  (sequenceValue K).onQuot (show small K ≤ (sequenceValue K).supp from le_rfl)

/-- Natural embedding as constant sequences. -/
def base : K →+* Extension K :=
  (reduce K).comp {
    toFun x := ⟨fun _ => x, ‖x‖₊, Eventually.of_forall fun _ => le_rfl⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }

theorem reduce_surjective : Function.Surjective (reduce K) := Ideal.Quotient.mk_surjective

variable {K}

theorem value_reduce (x : bounded K) : value K (reduce K x) = limit x := rfl

theorem tendsto_value (x : bounded K) :
    Tendsto (fun i => ‖x.val i‖₊) U (𝓝 (value K (reduce K x))) :=
  tendsto_limit x

theorem value_base (x : K) : value K (base K x) = ‖x‖₊ :=
  (tendsto_const_nhds (x := ‖x‖₊) (f := U)).limUnder_eq

instance extensionCharZero [CharZero K] : CharZero (Extension K) :=
  (RingHom.charZero_iff (base K).injective).mp inferInstance

/-- Termwise equality on a filter member is sufficient for equality after
reduction (the converse need not hold). -/
theorem reduce_eq_of_eventuallyEq {x y : bounded K} (h : x.val =ᶠ[U] y.val) :
    reduce K x = reduce K y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change Ideal.Quotient.mk (small K) (x-y) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_small_of_eventually_zero
  filter_upwards [h] with i hi
  exact sub_eq_zero.mpr hi

/-- A uniform bound on almost all entries survives reduction. -/
theorem value_reduce_le (x : bounded K) {r : ℝ≥0} (h : ∀ᶠ i in U, ‖x.val i‖₊ ≤ r) :
    value K (reduce K x) ≤ r := le_of_tendsto (tendsto_value x) h

/-- This includes unbounded sequences outside the chosen filter member. -/
theorem exists_with_limit {f : ℕ → K} {r : ℝ≥0} (h : Tendsto (fun i => ‖f i‖₊) U (𝓝 r)) :
    ∃ x : Extension K, value K x = r := by
  have hf : f ∈ bounded K := by
    refine ⟨r+1, ?_⟩
    exact (h.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ hi => le_of_lt hi)
  exact ⟨reduce K ⟨f,hf⟩, h.limUnder_eq⟩

end LeanK6.Ultra
