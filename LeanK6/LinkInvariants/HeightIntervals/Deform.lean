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

public import LeanK6.LinkInvariants.HeightIntervals.Cell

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

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

variable [Finite C] {p q r : MeshState C n} {s : Set (MeshState C n)}
    {d : FramedLink D}

theorem extend_decision (col : C → D) (a : Admissible p)
    (h : ∀ S ∈ 𝓝 p, ∃ q ∈ S, (∀ i, above p i = 0 → above q i = 0) ∧ Determined q col) :
    Determined p col := by
  obtain ⟨s,op,cv,hp,ha⟩ := cell a
  obtain ⟨q,hq,he,d,e⟩ := h _ (op.mem_nhds hp)
  exact ⟨d,inherit_read cv op hp ha hq he e⟩

theorem deform_decision (h : IsPreconnected s) (ha : ∀ p ∈ s, Admissible p)
    (f : ∀ p ∈ s, ∀ q ∈ s, ∀ i, above p i = 0 → above q i = 0)
    (hp : p ∈ s) (hq : q ∈ s) (e : Determined q col) : Determined p col := by
  let M := {r : MeshState C n | Determined r col}
  have op : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨d,hx⟩
    exact hx.near.mono fun _ h => ⟨_,h⟩
  let N := (closure (s ∩ M))ᶜ
  have on : IsOpen N := isClosed_closure.isOpen_compl
  have o : s ⊆ M ∪ N := by
    intro r hr
    apply or_iff_not_imp_right.mpr
    intro he
    have k : r ∈ closure (s ∩ M) := not_not.mp he
    refine extend_decision col (ha _ hr) ?_
    intro U hU
    obtain ⟨w,hw,mw,dw⟩ := mem_closure_iff_nhds.mp k U hU
    exact ⟨w,hw,f _ hr _ mw,dw⟩
  have g : s ∩ (M ∩ N) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hr =>
    hr.2.2 (subset_closure ⟨hr.1,hr.2.1⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp h _ _ op on o g with v|v
  · exact v hp
  exact (v hq (subset_closure ⟨hq,e⟩)).elim

theorem one_change (a : Admissible p) (i : Vertex C n)
    (flat : ∀ j, above p j = 0 → j = i)
    (col : C → D)
    (h : ∀ S ∈ 𝓝 p, ∃ q ∈ S, ∃ r ∈ S,
      ∃ (u : xyRegular q.1) (v : xyRegular r.1), above q i < 0 ∧ 0 < above r i ∧
        read q u a.count col = read r v a.count col) : Determined p col := by
  obtain ⟨s,op,cv,hp,ha⟩ := cell a
  obtain ⟨q,hq,r,hr,u,v,l,m,e⟩ := h _ (op.mem_nhds hp)
  obtain ⟨d,hd⟩ := determined (ha q hq).1 (regular_tilted u a.count).edges col
  obtain ⟨b,hb⟩ := determined (ha r hr).1 (regular_tilted v a.count).edges col
  have eq := (hd.eq u a.count).symm.trans (e.trans (hb.eq v a.count))
  subst b
  refine ⟨d,?_⟩
  filter_upwards [op.mem_nhds hp] with t ht reg hn
  have tt := regular_tilted reg hn
  have carry : ∀ {w}, w ∈ s → Reads w col d → 0 < above w i * above t i → Reads t col d := by
    intro w hw dw pos
    apply follow cv (fun _ h => (ha _ h).1) hw ht _ tt dw
    intro j _
    by_cases eq : above p j = 0
    · exact (flat j eq).symm ▸ pos
    have e := mul_pos ((ha _ hw).2 j eq) ((ha _ ht).2 j eq)
    rw [mul_mul_mul_comm] at e
    exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr eq)).mp e
  rcases lt_or_gt_of_ne (tt i) with z|z
  · exact (carry hq hd (mul_pos_of_neg_of_neg l z)).eq reg hn
  exact (carry hr hb (mul_pos m z)).eq reg hn

end LeanK6.Divisibility.Slabs
end

