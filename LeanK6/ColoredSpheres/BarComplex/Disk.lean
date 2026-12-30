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

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Elementary crossing relations and loop coinvariants (§3.3)

For a connected set of words with fixed content, invertible elementary transitions
identify the quotient of the direct sum by elementary differences with the loop
coinvariants at any one word. The canonical map is independent of a choice of path.
This holds for elementary crossings even before imposing braid relations.
-/
noncomputable section
open DirectSum
namespace LeanK6.ColoredSpheres.Disk

variable {k ι : Type*} [Field k] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)] (E : ∀ i j, Set (W i ≃ₗ[k] W j))

/-- Paths of elementary crossings in either direction, evaluated on the
word spaces. -/
inductive Path : ∀ {i j}, (W i ≃ₗ[k] W j) → Prop
  | refl (i : ι) : Path (LinearEquiv.refl k (W i))
  | edge {i j} {f : W i ≃ₗ[k] W j} (hf : f ∈ E i j) : Path f
  | inv {i j} {f : W i ≃ₗ[k] W j} (hf : Path f) : Path f.symm
  | cat {i j l} {f : W i ≃ₗ[k] W j} {g : W j ≃ₗ[k] W l} (hf : Path f)
      (hg : Path g) : Path (f.trans g)

/-- The connectedness hypothesis, applied at a chosen word. -/
def Connected (o : ι) : Prop := ∀ i, ∃ f : W i ≃ₗ[k] W o, Path E f

/-- The subspace of loop differences at o. -/
def loopRelations (o : ι) : Submodule k (W o) :=
  Submodule.span k {v | ∃ (f : W o ≃ₗ[k] W o), Path E f ∧ ∃ x, f x - x = v}

variable [DecidableEq ι]

/-- Relations between every pair of words joined by an elementary
positive transition. Inverse transitions need not be added. -/
def relations : Submodule k (⨁ i, W i) :=
  Submodule.span k {v | ∃ (i j : ι) (f : W i ≃ₗ[k] W j), f ∈ E i j ∧
    ∃ x, DirectSum.lof k ι W j (f x) - DirectSum.lof k ι W i x = v}

def wordMap (o : ι) : W o →ₗ[k] (⨁ i, W i) ⧸ relations E :=
  (relations E).mkQ.comp (DirectSum.lof k ι W o)

/-- Every path gives equal classes in the quotient. -/
theorem move {i j} {f : W i ≃ₗ[k] W j} (hf : Path E f) (x : W i) :
    wordMap E j (f x) = wordMap E i x := by
  induction hf with
  | refl => rfl
  | @edge i j f he =>
    apply (Submodule.Quotient.eq (relations E)).mpr
    exact Submodule.subset_span ⟨i,j,f,he,x,rfl⟩
  | @inv i j f h ih =>
    simpa only [LinearEquiv.apply_symm_apply] using (ih (f.symm x)).symm
  | cat hf hg ihf ihg => exact (ihg _).trans (ihf x)

theorem onto (o : ι) (hc : Connected E o) : Function.Surjective (wordMap E o) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    change ∃ x, wordMap E o x = (relations E).mkQ z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
    | of i x =>
      obtain ⟨f,hf⟩ := hc i
      exact ⟨f x,move E hf x⟩
    | add a b ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x+y,by rw [map_add,map_add,hx,hy]⟩

theorem kernel (o : ι) (hc : Connected E o) :
    LinearMap.ker (wordMap E o) = loopRelations E o := by
  choose t ht using hc
  let Q := loopRelations E o
  let back := DirectSum.toModule k ι (W o ⧸ Q)
    (fun i => Q.mkQ.comp (t i).toLinearMap)
  have hb (i : ι) (x : W i) : back (DirectSum.lof k ι W i x) = Q.mkQ (t i x) := by
    unfold back
    rw [DirectSum.toModule_lof]
    rfl
  have loop {g : W o ≃ₗ[k] W o} (hg : Path E g) (x : W o) :
      Q.mkQ (g x) = Q.mkQ x :=
    (Submodule.Quotient.eq Q).mpr (Submodule.subset_span ⟨g,hg,x,rfl⟩)
  have rel : relations E ≤ LinearMap.ker back := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,f,hf,x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,hb,hb,sub_eq_zero]
    have h := loop (((ht i).inv.cat (.edge hf)).cat (ht j)) (t i x)
    simpa only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using h
  apply le_antisymm
  · intro x hx
    have hx' := (Submodule.Quotient.mk_eq_zero (relations E)).mp
      (show (relations E).mkQ (DirectSum.lof k ι W o x) = 0 from hx)
    have he := LinearMap.mem_ker.mp (rel hx')
    rw [hb,loop (ht o)] at he
    exact (Submodule.Quotient.mk_eq_zero Q).mp he
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,move E hg,sub_self]

/-- The canonical identification from the loop quotient at any word. -/
def equiv (o : ι) (hc : Connected E o) :
    (W o ⧸ loopRelations E o) ≃ₗ[k] ((⨁ i, W i) ⧸ relations E) :=
  (Submodule.quotEquivOfEq _ _ (kernel E o hc).symm).trans
    ((wordMap E o).quotKerEquivOfSurjective (onto E o hc))

theorem equiv_word (o : ι) (hc : Connected E o) (x : W o) :
    equiv E o hc (Submodule.Quotient.mk x) = wordMap E o x := by
  rw [equiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Kernel condition in the exact form used for descent of functionals. -/
theorem kernel_le (o : ι) (hc : Connected E o) :
    LinearMap.ker (wordMap E o) ≤ Submodule.span k
      {v | ∃ (i : {g : W o ≃ₗ[k] W o // Path E g}) (x : W o), i.val.toLinearMap x - x = v} := by
  rw [kernel E o hc]
  apply Submodule.span_mono
  rintro _ ⟨g,hg,x,rfl⟩
  exact ⟨⟨g,hg⟩,x,rfl⟩

section Words
variable {C : Type*} {w : List C}

/-- All orderings of the fixed color content of w. -/
abbrev Words (w : List C) := {l : List C // l.Perm w}

variable {V : Words w → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (T : ∀ i j, Set (V i ≃ₗ[k] V j))

/-- There is an elementary crossing at every adjacent pair. -/
def AllSwaps : Prop :=
  ∀ (p : List C) (x y : C) (q : List C) (u v : Words w),
    u.val = p ++ y :: x :: q → v.val = p ++ x :: y :: q → (T u v).Nonempty

theorem path_of_perm (ht : AllSwaps T) {a b : List C} (h : a.Perm b)
    (p : List C) (u v : Words w) (hu : u.val = p ++ a) (hv : v.val = p ++ b) :
    ∃ f : V u ≃ₗ[k] V v, Path T f := by
  induction h generalizing p u v with
  | nil =>
    have he : u = v := Subtype.ext (hu.trans hv.symm)
    subst v
    exact ⟨_,.refl _⟩
  | cons x h ih =>
    exact ih (p ++ [x]) u v (by simpa using hu) (by simpa using hv)
  | swap x y l =>
    obtain ⟨f,hf⟩ := ht p x y l u v hu hv
    exact ⟨f,.edge hf⟩
  | @trans a b c hab hbc ih₁ ih₂ =>
    have hw : (p ++ b).Perm w := by
      apply (hab.append_left p).symm.trans
      rw [← hu]
      exact u.property
    obtain ⟨f,hf⟩ := ih₁ p u ⟨p ++ b,hw⟩ hu rfl
    obtain ⟨g,hg⟩ := ih₂ p ⟨p ++ b,hw⟩ v rfl hv
    exact ⟨_,hf.cat hg⟩

theorem connected_of_swaps (ht : AllSwaps T) (o : Words w) : Connected T o := by
  intro u
  exact path_of_perm T ht (u.property.trans o.property.symm) [] u o rfl rfl

def wordEquiv [DecidableEq (Words w)] (ht : AllSwaps T) (o : Words w) :
    (V o ⧸ loopRelations T o) ≃ₗ[k] ((⨁ i, V i) ⧸ relations T) :=
  equiv T o (connected_of_swaps T ht o)

end Words
end LeanK6.ColoredSpheres.Disk

