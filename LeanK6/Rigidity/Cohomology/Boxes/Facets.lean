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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# §4.6. A convex cover of the punctured normal slice upstairs

Index the real and imaginary coordinates by I ⊕ I. Adjoin their negative
sum and take the strict positive half-spaces in the given neighborhood.
The nerve consists of all proper subsets of the enlarged index set.
-/

noncomputable section

open Set Filter Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.Facets

variable {I : Type*}

private def coord : I ⊕ I → (I → ℂ) →L[ℝ] ℝ
  | .inl i => Complex.reCLM.comp (ContinuousLinearMap.proj (φ := fun _ : I => ℂ) i)
  | .inr i => Complex.imCLM.comp (ContinuousLinearMap.proj (φ := fun _ : I => ℂ) i)

variable [Fintype I]

private def form : Option (I ⊕ I) → (I → ℂ) →L[ℝ] ℝ
  | none => -∑ j : I ⊕ I, coord j
  | some j => coord j

private theorem form_none (x : I → ℂ) :
    form none x = -∑ j : I ⊕ I, coord j x := by
  simp [form]

/-- If all forms were nonpositive, every coordinate would vanish. -/
private theorem exists_positive {x : I → ℂ} (hx : x ≠ 0) :
    ∃ i : Option (I ⊕ I), 0 < form i x := by
  by_contra h
  have hn (i : Option (I ⊕ I)) : form i x ≤ 0 := le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hc (j : I ⊕ I) (_ : j ∈ Finset.univ) : coord j x ≤ 0 := hn (some j)
  have hs := hn none
  rw [form_none, neg_nonpos] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hc).mp ((Finset.sum_nonpos hc).antisymm hs)
  apply hx
  funext i
  exact Complex.ext (hz (.inl i) (Finset.mem_univ _)) (hz (.inr i) (Finset.mem_univ _))

open scoped Classical in
/-- Start with ones. For a deleted coordinate subtract the number of
forms there, making the coordinate sum equal to minus one. -/
private def entry (d : Option (I ⊕ I)) (j : I ⊕ I) : ℝ :=
  1 - if some j = d then (Fintype.card (I ⊕ I) : ℝ) + 1 else 0

private def point (d : Option (I ⊕ I)) : I → ℂ :=
  fun i => ⟨entry d (.inl i), entry d (.inr i)⟩

private theorem coord_point (d : Option (I ⊕ I)) (j : I ⊕ I) :
    coord j (point d) = entry d j := by
  cases j <;> rfl

private theorem positive_off {i d : Option (I ⊕ I)} (h : i ≠ d) :
    0 < form i (point d) := by
  classical
  cases i with
  | some j =>
    rw [form, coord_point]
    simp [entry, h]
  | none =>
    cases d with
    | none => exact (h rfl).elim
    | some k =>
      rw [form_none, neg_pos]
      simp [coord_point, entry, Finset.sum_sub_distrib]

omit [Fintype I] in
/-- Every ray admits a positive parameter in the prescribed neighborhood. -/
private theorem scale_mem {D : Set (I → ℂ)} (hD : IsOpen D) (h0 : 0 ∈ D) (x : I → ℂ) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ D := by
  have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), t • x ∈ D :=
    (hD.preimage hc).mem_nhds (by simpa using! h0)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hp.and (hm.filter_mono nhdsWithin_le_nhds)).exists

variable [Nonempty I]

private theorem not_all_positive (x : I → ℂ) :
    ¬ ∀ i : Option (I ⊕ I), 0 < form i x := by
  intro h
  have hp : 0 < ∑ j : I ⊕ I, coord j x :=
    Finset.sum_pos (fun j _ => h (some j)) Finset.univ_nonempty
  have hn := h none
  rw [form_none, neg_pos] at hn
  exact (not_lt_of_ge hp.le) hn

/-- The punctured neighborhood has an open convex cover in which exactly
the proper subfamilies have nonempty intersection. -/
theorem cover {D : Set (I → ℂ)} (hD : IsOpen D) (cD : Convex ℝ D) (h0 : 0 ∈ D) :
    ∃ U : Option (I ⊕ I) → Set (I → ℂ),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      (⋃ i, U i) = D \ {0} ∧
      ∀ s : Set (Option (I ⊕ I)), (⋂ i ∈ s, U i).Nonempty ↔ s ≠ Set.univ := by
  refine ⟨fun i => D ∩ {x | 0 < form i x}, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hD.inter (isOpen_lt continuous_const (form i).continuous),
      cD.inter (convex_halfSpace_gt (form i).toLinearMap.isLinear 0)⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hx, hi⟩
      refine ⟨hx, ?_⟩
      change x ≠ 0
      intro hx0
      change 0 < form i x at hi
      simp [hx0] at hi
    · rintro ⟨hx, hx0⟩
      obtain ⟨i, hi⟩ := exists_positive (x := x) hx0
      exact ⟨i, hx, hi⟩
  · intro s
    constructor
    · rintro ⟨x, hx⟩ rfl
      exact not_all_positive x (fun i => (mem_iInter₂.mp hx i (mem_univ i)).2)
    · intro hs
      obtain ⟨d, hd⟩ := (ne_univ_iff_exists_notMem s).mp hs
      obtain ⟨t, ht, htx⟩ := scale_mem hD h0 (point d)
      refine ⟨t • point d, mem_iInter₂.mpr ?_⟩
      intro i hi
      refine ⟨htx, ?_⟩
      change 0 < form i (t • point d)
      rw [map_smul, smul_eq_mul]
      exact mul_pos ht (positive_off (fun e => hd (e ▸ hi)))

/-- A nonempty open convex tangential factor preserves the same nerve.
Projection and a fixed point of the factor work even for the empty subfamily. -/
theorem cover_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (I → ℂ)} {V : Set F}
    (hD : IsOpen D) (cD : Convex ℝ D) (h0 : 0 ∈ D)
    (hV : IsOpen V) (cV : Convex ℝ V) (vV : V.Nonempty) :
    ∃ U : Option (I ⊕ I) → Set ((I → ℂ) × F),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      (⋃ i, U i) = (D \ {0}) ×ˢ V ∧
      ∀ s : Set (Option (I ⊕ I)), (⋂ i ∈ s, U i).Nonempty ↔ s ≠ Set.univ := by
  obtain ⟨U, hU, hUnion, hInt⟩ := cover hD cD h0
  obtain ⟨v, hv⟩ := vV
  refine ⟨fun i => U i ×ˢ V, fun i => ⟨(hU i).1.prod hV, (hU i).2.prod cV⟩, ?_, ?_⟩
  · rw [← iUnion_prod_const, hUnion]
  · intro s
    rw [← hInt s]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.1, mem_iInter₂.mpr fun i hi => (mem_iInter₂.mp hp i hi).1⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, v), mem_iInter₂.mpr fun i hi => ⟨mem_iInter₂.mp hx i hi, hv⟩⟩

end LeanK6.PeriodMaps.Sphere.Geo.Facets
