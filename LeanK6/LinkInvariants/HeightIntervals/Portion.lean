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

public import LeanK6.LinkInvariants.HeightIntervals.AtVertex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

variable {es fs : List (Event V)} {l r u' : List V}

def portion (a b : ℝ) (es : List (Event V)) :=
  es.filter fun e => decide (a < e.height ∧ e.height < b)

theorem mem_portion {e : Event V} :
    e ∈ portion a b es ↔ e ∈ es ∧ a < e.height ∧ e.height < b := by
  simp only [portion,List.mem_filter,decide_eq_true_eq]

theorem portion_split (ab : a < b) (bc : b < c)
    (ord : es.Pairwise fun e f => e.height < f.height)
    (reg : ∀ e ∈ es, e.height ≠ b) :
    portion a c es = portion a b es ++ portion b c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first,ord⟩ := List.pairwise_cons.mp ord
    have q := ih ord (fun f hf => reg f (.tail _ hf))
    rcases lt_or_gt_of_ne (reg _ (.head _)) with he|he
    · by_cases h : a < e.height
      · simp [portion,h,he,he.not_gt,he.trans bc] at q ⊢
        exact q
      simp [portion,h,he,he.not_gt] at q ⊢
      exact q
    · have empty : portion a b es = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro f hf
        obtain ⟨m,_,n⟩ := mem_portion.mp hf
        exact (he.trans (first f m)).not_gt n
      rw [empty,List.nil_append] at q
      unfold portion at *
      simp only [List.filter_cons,he,he.not_gt,ab.trans he,and_false,
        true_and,decide_false,Bool.false_eq_true,↓reduceIte,empty,List.nil_append,q]

theorem portion_all (h : ∀ e ∈ es, a < e.height ∧ e.height < b) : portion a b es = es :=
  List.filter_eq_self.mpr fun _ he => decide_eq_true (h _ he)

theorem prefix_runs (p : Runs l (es ++ fs) r) (q : Runs l es u') : Runs u' fs r := by
  induction es generalizing l with
  | nil =>
    change l = u' at q
    subst l
    exact p
  | cons e es ih => exact ih p.2 q.2

theorem piece_prefix (T : Trace σ X Y Z es) (g : ¬ Critical σ X Y b) :
    ∃ s, Runs [] (es.filter fun e => decide (e.height < b)) s ∧ Slice σ X Y b s := by
  obtain ⟨pre,post,s,rfl,l,r,p,_,u⟩ := T.slice g
  have e : (post.filter fun e => decide (e.height < b)) = [] := by
    exact List.filter_eq_nil_iff.mpr fun f hf => by simp [(r f hf).not_gt]
  rw [List.filter_append,e,List.append_nil,List.filter_eq_self.mpr (fun f hf => decide_eq_true (l f hf))]
  exact ⟨s,p,u⟩

theorem prefix_portion (T : Trace σ X Y Z es) (g : ¬ Critical σ X Y a) (ab : a < b) :
    (es.filter fun e => decide (e.height < b)) =
      (es.filter fun e => decide (e.height < a)) ++ portion a b es := by
  obtain ⟨pre,post,s,rfl,l,r,_,_,_⟩ := T.slice g
  have v : (post.filter fun e => decide (e.height < a)) = [] :=
    List.filter_eq_nil_iff.mpr fun f hf => by simp [(r f hf).not_gt]
  have w : portion a b pre = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun f hf =>
      ((mem_portion.mp hf).2.1.not_gt (l f (mem_portion.mp hf).1))
  have q : portion a b post = post.filter fun e => decide (e.height < b) :=
    List.filter_congr fun f hf => by simp [r f hf]
  unfold portion at *
  rw [List.filter_append,List.filter_append,List.filter_append,v,w,q,List.append_nil,
    List.nil_append,List.filter_eq_self.mpr (fun f hf => decide_eq_true ((l f hf).trans ab)),
    List.filter_eq_self.mpr (fun f hf => decide_eq_true (l f hf))]

theorem runs_portion (T : Trace σ X Y Z es) (ga : ¬ Critical σ X Y a) (gb : ¬ Critical σ X Y b)
    (ab : a < b) (sa : Slice σ X Y a l) (sb : Slice σ X Y b r) :
    Runs l (portion a b es) r := by
  obtain ⟨l',p,s⟩ := piece_prefix T ga
  obtain ⟨r',q,u⟩ := piece_prefix T gb
  rw [s.unique sa] at p
  rw [u.unique sb,prefix_portion T ga ab] at q
  exact prefix_runs q p

end LeanK6.Divisibility.Slabs
end

