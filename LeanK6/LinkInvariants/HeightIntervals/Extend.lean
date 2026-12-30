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

public import LeanK6.LinkInvariants.HeightIntervals.Cuts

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

theorem avoid {T : Set ℝ} (ht : T.Finite) {P : ℝ → Prop} (e : ∀ᶠ x in 𝓝 h, P x) :
    ∃ x, P x ∧ x ∉ T := by
  obtain ⟨u,v,g,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨x,hx,k⟩ := (Ioo_infinite (g.1.trans g.2)).exists_notMem_finite ht
  exact ⟨x,m hx,k⟩

theorem avoid_before {T : Set ℝ} (ht : T.Finite) {P : ℝ → Prop} (e : ∀ᶠ x in 𝓝 h, P x) :
    ∃ x, P x ∧ x < h ∧ x ∉ T := by
  obtain ⟨u,v,g,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨x,⟨l,r⟩,k⟩ := (Ioo_infinite g.1).exists_notMem_finite ht
  exact ⟨x,m ⟨l,r.trans g.2⟩,r,k⟩

theorem connect_open {P : ℝ → Prop} (dense : ∀ c (U : Set ℝ), U ∈ 𝓝 c → ∃ t ∈ U, t < c ∧ P t)
    {R : ℝ → ℝ → Prop} (paste : ∀ {a b c}, a < b → b < c → P a → P b → P c → R a b → R b c → R a c)
    (around : ∀ h : ℝ, ∃ U : Set ℝ, IsOpen U ∧ h ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, a < b → P a → P b → R a b)
    (ab : a < b) (ha : P a) (hb : P b) : R a b := by
  choose U op mem localStep using around
  let G (h : ℝ) := (Subtype.val : Icc a b → ℝ) ⁻¹' (U h)
  have oG (h : ℝ) : IsOpen (G h) := (op h).preimage continuous_subtypeVal
  obtain ⟨t,t₀,mon,⟨m,tm⟩,step⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc ab.le oG
      (fun s _ => mem_iUnion.mpr ⟨s.val,mem s.val⟩)
  have reach (n : ℕ) : ∀ᶠ x in 𝓝 (t n).val, a < x → P x → R a x := by
    induction n with
    | zero =>
      rw [t₀]
      filter_upwards [(op a).mem_nhds (mem a)] with x hx ax px
      exact localStep a _ (mem a) _ hx ax ha px
    | succ n ih =>
      obtain ⟨h,s⟩ := step n
      have le := mon (Nat.le_succ n)
      have l : (t n).val ∈ U h := s ⟨le_rfl,le⟩
      have r : (t (n+1)).val ∈ U h := s ⟨le,le_rfl⟩
      have m := (op h).mem_nhds r
      rcases (t n).property.1.eq_or_lt with e|e
      · rw [← e] at l
        filter_upwards [m] with x hx ax px
        exact localStep h _ l _ hx ax ha px
      have q := ih.and ((eventually_mem_set.mpr ((op h).mem_nhds l)).and (eventually_gt_nhds e))
      obtain ⟨z,⟨hz,hz',az⟩,zl,pz⟩ := dense _ _ q
      have lt : z < (t (n+1)).val := zl.trans_le le
      filter_upwards [m,eventually_gt_nhds lt] with x hx zx _ px
      exact paste az zx ha pz px (hz az pz) (localStep h _ hz' _ hx zx pz px)
  have f := reach m
  rw [tm m le_rfl] at f
  exact f.self_of_nhds ab hb

theorem connect_free [Finite V] {R : ℝ → ℝ → Prop}
    (paste : ∀ {a b c}, a < b → b < c → Free y a → Free y b → Free y c → R a b → R b c → R a c)
    (around : ∀ h : ℝ, ∃ U : Set ℝ, IsOpen U ∧ h ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, a < b → Free y a → Free y b → R a b)
    (ab : a < b) (ha : Free y a) (hb : Free y b) : R a b := by
  refine connect_open ?_ paste around ab ha hb
  intro c U h
  obtain ⟨t,ht,lt,m⟩ := avoid_before (Set.finite_range y) (eventually_mem_set.mpr h)
  exact ⟨t,ht,lt,fun i e => m ⟨i,e⟩⟩

end LeanK6.Divisibility.Slabs
end

