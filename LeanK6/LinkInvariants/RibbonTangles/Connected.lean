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

public import LeanK6.LinkInvariants.RibbonTangles.Tree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A spanning tree, the exact number of handles and the structural factors (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


variable {I : Type*} {K : Type*} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq E]
    {d : I → ℕ} {c : E → I} {G : Wiring V E}
    {D : Diag K d} {A : Entries V (Index d c) K}
    {N : ℕ} {Allowed : K → Prop}

namespace Network

/-- At each step, add a vertex across the cut. The sum over the joined pairs is taken with
all other assignments fixed. -/
private theorem grow [DecidableEq V] (h : Network G D c A)
    (κ : Calculus D N Allowed) (hc : G.Connected) (x : Choice d c)
    (S : Finset V) (T : List E) (B : Chart K d c) (hs : S.Nonempty)
    (ht : T.Nodup) (hk : T.length + 1 = S.card)
    (hi : ∀ e ∈ T, G.src e ∈ S ∧ G.dst e ∈ S)
    (hb : Piece G D c S T B)
    (hv : ∀ y, B y y = sumWires d c T y (fun z => ∏ w ∈ S, A w z z)) :
    ∃ (l : List E) (C : Chart K d c), l.Nodup ∧ l.length = excess V E ∧
      Shows D c l l C ∧ contract A = sumWires d c l x (fun y => C y y) := by
  by_cases hfull : S = Finset.univ
  · subst S
    obtain ⟨u,v,hu,hw,hb⟩ := hb
    have hu' (e : E) : e ∈ u ↔ e ∉ T := by simp [hu.mem]
    have hperm := (List.perm_ext_iff_of_nodup hw.nodup hu.nodup).mpr
      (fun e => by simp [hw.mem,hu.mem])
    have hnd : (u ++ T).Nodup := by
      refine List.nodup_append.mpr ⟨hu.nodup,ht,?_⟩
      intro a ha b hb he
      subst b
      exact (hu' a).mp ha hb
    have hall (e : E) : e ∈ u ++ T := by
      rw [List.mem_append,hu']
      exact (Classical.em _).symm
    have hlen : (u ++ T).toFinset = Finset.univ := by
      exact Finset.eq_univ_of_forall fun e => List.mem_toFinset.mpr (hall e)
    have hsize := List.toFinset_card_of_nodup hnd
    rw [hlen,Finset.card_univ,List.length_append] at hsize
    rw [Finset.card_univ] at hk
    refine ⟨u,B,hu.nodup,by unfold excess; omega,κ.reorder hb (.refl _) hperm,?_⟩
    rw [contract,← sumWires_complete _ hnd hall x,sumWires_append]
    simp only [hv]
  obtain ⟨e,he⟩ : ∃ e, ¬(G.src e ∈ S ↔ G.dst e ∈ S) := by
    by_contra! hall
    obtain ⟨v,hv⟩ := hs
    exact hfull (Finset.eq_univ_of_forall fun w =>
      (hc (· ∈ S) (fun e _ => hall e) v w).mp hv)
  have het : e ∉ T := fun h => he (iff_of_true (hi e h).1 (hi e h).2)
  obtain ⟨w,hw,hor⟩ : ∃ w, w ∉ S ∧ ((G.src e ∈ S ∧ G.dst e ∈ ({w} : Finset V)) ∨
      (G.src e ∈ ({w} : Finset V) ∧ G.dst e ∈ S)) := by
    by_cases ha : G.src e ∈ S
    · exact ⟨G.dst e,fun h => he (iff_of_true ha h),Or.inl ⟨ha,Finset.mem_singleton_self _⟩⟩
    · exact ⟨G.src e,ha,Or.inr ⟨Finset.mem_singleton_self _,
        Classical.byContradiction fun h => he (iff_of_false ha h)⟩⟩
  have hd : Disjoint S {w} := Finset.disjoint_singleton_right.mpr hw
  obtain ⟨C,hC,heq⟩ := hb.merge ((h w).away hi hd) κ hd het hor
  have hcard : (S ∪ {w}).card = S.card + 1 := by
    rw [Finset.card_union_of_disjoint hd,Finset.card_singleton]
  apply grow h κ hc x (S ∪ {w}) (e :: T) C
      ⟨w,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      (List.nodup_cons.mpr ⟨het,ht⟩) (by rw [List.length_cons,hcard,hk]) _ hC
  · intro y
    rw [heq,sumWires]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hv, Finset.prod_union hd, Finset.prod_singleton]
    rw [sumWires_factor]
    intro a ha z j
    exact h.outside (e := a) (w := w)
      (fun k => hw (k ▸ (hi a ha).1)) (fun k => hw (k ▸ (hi a ha).2)) z j
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [Finset.mem_union]
      tauto
    · exact ⟨Finset.mem_union_left _ (hi a ha).1,Finset.mem_union_left _ (hi a ha).2⟩
termination_by Fintype.card V - S.card
decreasing_by
  have hx := Finset.card_le_univ (S ∪ {w})
  omega

/-- One surviving pair for each non-tree edge, including every loop. -/
theorem after_tree [Nonempty V] (h : Network G D c A) (κ : Calculus D N Allowed)
    (hc : G.Connected) (x : Choice d c) :
    ∃ (l : List E) (C : Chart K d c), l.Nodup ∧ l.length = excess V E ∧
      Shows D c l l C ∧ contract A = sumWires d c l x (fun y => C y y) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  exact grow h κ hc x {w} [] (A w) (Finset.singleton_nonempty _) (by simp)
    (by simp) (by simp) (h w) (fun y => by simp [sumWires])

end Network

/-- Each two-output vertex is an inverse trace pairing, so it carries
precisely the extra factor N². -/
def weighted (N : ℕ) (G : Wiring V E) (A : Entries V (Index d c) K) :
    Entries V (Index d c) K :=
  fun w x y => ((N : K)^2)^(if G.outputs w = 2 then 1 else 0 : ℕ) * A w x y

theorem weighted_contract (N : ℕ) (G : Wiring V E) (A : Entries V (Index d c) K) :
    contract (weighted N G A) = (N : K)^(2 * G.arityCount 2) * contract A := by
  rw [pow_mul]
  simp only [contract,weighted,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Wiring.arityCount,Finset.mul_sum]

theorem Network.expansion [Nonempty V] (h : Network G D c A) (κ : Calculus D N Allowed)
    (hc : G.Connected) :
    Expansion Allowed N G (contract (weighted N G A)) := by
  cases isEmpty_or_nonempty (Choice d c) with
  | inl he =>
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_⟩
    simp [contract]
  | inr he =>
    obtain ⟨x⟩ := he
    obtain ⟨l,C,hl,hb,hC,he⟩ := h.after_tree κ hc x
    obtain ⟨n,z,J,hJ,hval⟩ := κ.seal hC hl x
    refine ⟨n,z,J,hJ,?_⟩
    rw [weighted_contract,he,mul_left_comm,← hb,hval]

end LeanK6.Ribbon
