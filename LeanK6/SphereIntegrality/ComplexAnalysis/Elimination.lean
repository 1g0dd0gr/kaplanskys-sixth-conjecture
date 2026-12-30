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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Decisions

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module Finset
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} {c z w : ℂ} {R : ℝ} {f b : E × ℂ → ℂ}

def eligible (f b : E × ℂ → ℂ) (c : ℂ) (R : ℝ) (s : Finset (E × ℂ → ℂ)) (y : E) :=
  (zeros (fiber f y) c R).filter fun z => b (y,z) ≠ 0 ∧ ∀ g ∈ s, g (y,z) = 0

variable {s : Finset (E × ℂ → ℂ)}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem eligible_insert (f b : E × ℂ → ℂ) (c : ℂ) (R : ℝ) (s : Finset (E × ℂ → ℂ))
    (a : E × ℂ → ℂ) (y : E) :
    (eligible f b c R (insert a s) y).card =
      (eligible f b c R s y).card - (eligible f (fun p => b p * a p) c R s y).card := by
  have e := @card_filter_add_card_filter_not ℂ (eligible f b c R s y) (fun z => a (y,z) = 0) _ _
  have h : (eligible f b c R s y).filter (fun z => a (y,z) = 0) =
      eligible f b c R (insert a s) y := by
    ext z
    simp only [eligible,mem_filter,Finset.mem_insert,or_imp,forall_and,forall_eq]
    tauto
  have k : (eligible f b c R s y).filter (fun z => ¬ a (y,z) = 0) =
      eligible f (fun p => b p * a p) c R s y := by
    ext z
    simp only [eligible,mem_filter,ne_eq,mul_eq_zero,not_or]
    tauto
  rw [h,k] at e
  omega

variable [FiniteDimensional ℂ E]

theorem eligible_count (h : Tube f x c R) (k : ∀ z ∈ closedBall c R, Hol b (x,z))
    (a : ∀ g ∈ s, ∀ z ∈ closedBall c R, Hol g (x,z)) :
    Decided (fun y => (eligible f b c R s y).card) x := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    simpa only [eligible,activeRoots,fiber,Finset.notMem_empty,false_implies,implies_true,and_true]
      using decided_count h k
  | insert g s _ ih =>
    have u : ∀ l ∈ s, ∀ z ∈ closedBall c R, Hol l (x,z) := fun _ m => a _ (mem_insert_of_mem m)
    simp only [eligible_insert]
    exact (ih k u).sub (ih (fun z m => (k z m).mul (a g (mem_insert_self _ _) z m)) u)

def projected (f b : E × ℂ → ℂ) (c : ℂ) (R : ℝ) (s : Finset (E × ℂ → ℂ)) (y : E) :=
  ∃ z ∈ closedBall c R, f (y,z) = 0 ∧ b (y,z) ≠ 0 ∧ ∀ g ∈ s, g (y,z) = 0

theorem projection (h : Tube f x c R) (k : ∀ z ∈ closedBall c R, Hol b (x,z))
    (a : ∀ g ∈ s, ∀ z ∈ closedBall c R, Hol g (x,z)) : Decided (projected f b c R s) x := by
  refine ((eligible_count h k a).map (fun n => 0 < n)).congr ?_
  filter_upwards [h.near] with y e
  apply propext
  simp only [card_pos,Finset.Nonempty,eligible,mem_filter,e.disc.mem,fiber,projected,and_assoc]

theorem Tube.decided_card (h : Tube f x c R) :
    Decided (fun y => (zeros (fiber f y) c R).card) x := by
  simpa only [activeRoots,fiber,ne_eq,one_ne_zero,not_false_eq_true,filter_true] using
    decided_count h (b := fun _ => 1) (fun _ _ => Hol.const _)

omit [FiniteDimensional ℂ E] in
theorem Decided.isolate {P : E → Prop} (h : Decided P x)
    (a : ∃ᶠ y in 𝓝[≠] x, P y) :
    ∃ (s : Finset (E → ℂ)) (b : E → ℂ), (∀ g ∈ s, Hol g x) ∧ Hol b x ∧
      (∃ᶠ y in 𝓝[≠] x, b y ≠ 0 ∧ ∀ g ∈ s, g y = 0) ∧
      ∀ᶠ y in 𝓝 x, b y ≠ 0 → (∀ g ∈ s, g y = 0) → P y := by
  obtain ⟨t,k,U,u,r⟩ := h
  have d : ∃ I : ↥t → Prop, ∃ᶠ y in 𝓝[≠] x, P y ∧ y ∈ U ∧ ∀ i : ↥t, i.val y = 0 ↔ I i := by
    rw [← frequently_exists]
    exact (a.and_eventually (show ∀ᶠ y in 𝓝[≠] x, y ∈ U from mem_nhdsWithin_of_mem_nhds u)).mono
      fun y m => ⟨fun i => i.val y = 0,m.1,m.2,fun _ => Iff.rfl⟩
  obtain ⟨I,w⟩ := d
  obtain ⟨z,b,l,e⟩ := w.exists
  let s := t.filter (fun f => f z = 0)
  let p := t.filter (fun f => f z ≠ 0)
  let q := fun y => ∏ g ∈ p, g y
  have j (y : E) : (q y ≠ 0 ∧ ∀ g ∈ s, g y = 0) ↔ Same t y z := by
    unfold q
    rw [prod_ne_zero_iff]
    constructor
    · rintro ⟨n,m⟩ g hg
      exact ⟨fun a => by_contra fun u => n _ (mem_filter.mpr ⟨hg,u⟩) a,
        fun h => m _ (mem_filter.mpr ⟨hg,h⟩)⟩
    exact fun h => ⟨fun g hg r => (mem_filter.mp hg).2 ((h _ (mem_filter.mp hg).1).mp r),
      fun g hg => (h _ (mem_filter.mp hg).1).mpr (mem_filter.mp hg).2⟩
  refine ⟨s,q,fun _ a => k _ (mem_filter.mp a).1,Hol.product (f := fun g => g)
    (fun _ a => k _ (mem_filter.mp a).1),?_,?_⟩
  · exact w.mono fun y h => (j y).mpr fun g hg => (h.2.2 ⟨g,hg⟩).trans (e ⟨g,hg⟩).symm
  filter_upwards [u] with y m n o
  rwa [r y m z l ((j y).mp ⟨n,o⟩)]

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
