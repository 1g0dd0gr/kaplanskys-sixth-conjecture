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

public import LeanK6.Moduli.MarkedSpheres.Screens

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] (x : Stable m r) {i j k a b : Fin m}

theorem outside (h : i ≠ j) (out : k ∉ domain x i j) :
    ∀ᶠ u : Roots m r in stalk x, ‖u.confVal j - u.confVal i‖ < ‖u.confVal k - u.confVal i‖ := by
  rw [mem_support,not_not] at out
  have p := project_tendsto x i k j
  rw [out] at p
  let B := Metric.closedBall (0 : ℂ) 1
  have hc : IsClosed (OnePoint.some '' B : Set (OnePoint ℂ)) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have n : OnePoint.infty ∈ (OnePoint.some '' B : Set (OnePoint ℂ))ᶜ := by
    rintro ⟨z,_,e⟩
    exact OnePoint.coe_ne_infty z e
  filter_upwards [p.eventually (hc.isOpen_compl.mem_nhds n)] with u hu
  by_contra! small
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (u.confVal_injective.ne h.symm))
  exact hu ⟨normalize u.confVal i k j,by
    rw [Metric.mem_closedBall,dist_zero_right,normalize,norm_div,div_le_iff₀ hp,one_mul]
    exact small,rfl⟩

theorem through (h : i ≠ j) (hk : k ∈ domain x i j) :
    ∃ a, k ≠ a ∧ domain x k a = domain x i j := by
  rcases ne_or_eq (screen x i j k) (screen x i j i) with ne|e
  · exact ⟨i,fun q => ne (congrArg _ q),equal_domain x h hk (screen_zero x i j).1 ne⟩
  have ne : screen x i j k ≠ screen x i j j := by
    rw [e,(screen_zero x i j).2,(screen_one x h).2]
    exact zero_ne_one
  exact ⟨j,fun q => ne (congrArg _ q),equal_domain x h hk (screen_one x h).1 ne⟩

theorem laminar (h : i ≠ j) (g : a ≠ b) (hk : k ∈ domain x i j) (hl : k ∈ domain x a b) :
    domain x i j ⊆ domain x a b ∨ domain x a b ⊆ domain x i j := by
  obtain ⟨p,hp,ep⟩ := through x h hk
  obtain ⟨q,hq,eq⟩ := through x g hl
  rw [← ep,← eq]
  by_cases h₁ : p ∈ domain x k q
  · exact .inl fun _ hm => (compose x hq hp (screen_zero x k q).1 h₁ hm).1
  by_cases h₂ : q ∈ domain x k p
  · exact .inr fun _ hm => (compose x hp hq (screen_zero x k p).1 h₂ hm).1
  obtain ⟨_,lt,gt⟩ := ((outside x hq h₁).and (outside x hp h₂)).exists
  exact (lt_asymm lt gt).elim

theorem smaller (h : i ≠ j) (g : a ≠ b) (le : domain x a b ⊂ domain x i j)
    (hk : k ∈ domain x a b) :
    screen x i j k = screen x i j a := by
  have ha := le.1 (screen_zero x a b).1
  have hb := le.1 (screen_one x g).1
  have same : screen x i j b = screen x i j a := by
    by_contra hn
    exact le.2 (equal_domain x h ha hb (Ne.symm hn)).symm.subset
  rw [(compose x h g ha hb hk).2,same,sub_self,zero_mul,add_zero]

def occurs (S : Cluster m) : Prop := ∃ i j, i ≠ j ∧ domain x i j = S

def choosePoints (S : Cluster m) : Fin m → ℂ :=
  if h : occurs x S then screen x h.choose h.choose_spec.choose else 0

omit [NeZero r] in
theorem chosen {S : Cluster m} (h : occurs x S) :
    ∃ i j, i ≠ j ∧ domain x i j = S ∧ choosePoints x S = screen x i j := by
  refine ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2,?_⟩
  rw [choosePoints,dite_eq_left h]

def reconstruct : Tree m where
  vertices := univ.filter (occurs x)
  point := choosePoints x
  stable S v := by
    obtain ⟨a,b,ne,rfl,he⟩ := chosen x (mem_filter.mp v).2
    refine ⟨a,(screen_zero x a b).1,b,(screen_one x ne).1,?_⟩
    rw [he,(screen_zero x a b).2,(screen_one x ne).2]
    exact zero_ne_one
  separates i j g := by
    have v : occurs x (domain x i j) := ⟨i,j,g,rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero x i j).1,(screen_one x g).1,?_⟩
    obtain ⟨a,b,h,e,he⟩ := chosen x v
    rw [he]
    exact separate x h g e.symm
  nested := by
    intro S T u v k hk hl
    obtain ⟨i,j,h,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp v).2
    exact laminar x h g hk hl
  constant := by
    intro S T u v le k l hk hl
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨i,j,h,rfl,he⟩ := chosen x (mem_filter.mp v).2
    rw [he,smaller x h g le hk,smaller x h g le hl]


theorem fork_domain (g : i ≠ j) : (reconstruct x).Fork (domain x i j) i j := by
  have v : occurs x (domain x i j) := ⟨i,j,g,rfl⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero x i j).1,(screen_one x g).1,?_⟩
  obtain ⟨a,b,h,e,he⟩ := chosen x v
  change choosePoints x _ _ ≠ choosePoints x _ _
  rw [he]
  exact separate x h g e.symm

theorem reconstruct_coord : (reconstruct x).coord = project x := by
  funext i k j
  by_cases g : i = j
  · rw [g,Tree.coord_diag,project_diag]
  rw [(fork_domain x g).formula]
  by_cases hk : k ∈ domain x i j
  · rw [ite_eq_left hk]
    obtain ⟨a,b,h,e,he⟩ := chosen x (show occurs x (domain x i j) from ⟨i,j,g,rfl⟩)
    change ((normalize (choosePoints _ _) _ _ _ : ℂ) : OnePoint ℂ) = _
    have ha := (screen_zero x i j).1
    have hb := (screen_one x g).1
    have hz := coe_value (mem_support.mp hk)
    rw [← e] at ha hb hk
    have hq := rebase x h ha hb (separate x h g e.symm) hk
    rw [he,← hq.2]
    exact hz
  · rw [ite_eq_right hk]
    exact (not_not.mp (mt mem_support.mpr hk)).symm

end LeanK6.Divisibility.Moduli
end
