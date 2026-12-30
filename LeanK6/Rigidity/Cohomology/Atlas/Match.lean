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

public import LeanK6.Rigidity.Cohomology.Atlas.PathClasses

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Functorial comparison of holonomy for paths with distinct source
spaces. Only local compatibility of increments is used. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas.Charts

variable {X Y G H J K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]
  {x y : X} {u v : Y} (D : Charts X G J) (E : Charts Y H K)
  (φ : G →* H) (p : Path x y) (q : Path u v)

def Matches : Prop :=
  ∀ t i j, p t ∈ D.U i → q t ∈ E.U j →
    ∀ᶠ s in 𝓝 t, φ (D.val i (p t) (p s)) = E.val j (q t) (q s)

theorem Matches.on_piece (h : Matches D E φ p q) {a b : I} (hab : a ≤ b) {i : J} {j : K}
    (hi : ∀ t ∈ Icc a b, p t ∈ D.U i) (hj : ∀ t ∈ Icc a b, q t ∈ E.U j) :
    φ (D.val i (p a) (p b)) = E.val j (q a) (q b) := by
  refine (isPreconnected_Icc (a:=a) (b:=b)).induction₂
    (fun c d => φ (D.val i (p c) (p d)) = E.val j (q c) (q d)) ?_ ?_ ?_
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  · intro t ht
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (h t i j (hi t ht) (hj t ht))
  · intro s t z _ _ _ hs ht
    have he := congrArg₂ (· * ·) hs ht
    simpa only [← map_mul,val,mul_assoc,mul_inv_cancel_left] using he
  · intro s t _ _ hs
    simpa only [← map_inv,val,mul_inv_rev,inv_inv] using congrArg Inv.inv hs

theorem Matches.transport (h : Matches D E φ p q) : φ (D.T p) = E.T q := by
  let U (a : J × K) := (p ⁻¹' D.U a.1) ∩ (q ⁻¹' E.U a.2)
  have op (a : J × K) : IsOpen (U a) :=
    ((D.op a.1).preimage p.continuous).inter ((E.op a.2).preimage q.continuous)
  have cover : (univ : Set I) ⊆ ⋃ a, U a := by
    intro s _
    obtain ⟨i,hi⟩ := D.cov (p s)
    obtain ⟨j,hj⟩ := E.cov (q s)
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  obtain ⟨t,t0,mon,⟨m,tm⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op cover
  have step (n : ℕ) : ∃ g, D.Transit p 0 (t n) g ∧ E.Transit q 0 (t n) (φ g) := by
    induction n with
    | zero =>
      rw [t0]
      refine ⟨1,Transit.refl _ _ _,?_⟩
      rw [map_one]
      exact Transit.refl _ _ _
    | succ n ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      obtain ⟨⟨i,j⟩,hij⟩ := sub n
      have hi := fun s hs => (hij (show s ∈ Icc (t n) (t (n+1)) from hs)).1
      have hj := fun s hs => (hij (show s ∈ Icc (t n) (t (n+1)) from hs)).2
      refine ⟨_,hg.join (Transit.piece i (mon n.le_succ) hi),?_⟩
      rw [map_mul,h.on_piece D E φ p q (mon n.le_succ) (i:=i) (j:=j) hi hj]
      exact hg'.join (Transit.piece j (mon n.le_succ) hj)
  obtain ⟨g,hg,he⟩ := step m
  rw [tm m le_rfl] at hg he
  rw [Transit.unique p.continuous (D.reads p) hg]
  exact Transit.unique q.continuous he (E.reads q)

end LeanK6.PeriodMaps.Atlas.Charts
