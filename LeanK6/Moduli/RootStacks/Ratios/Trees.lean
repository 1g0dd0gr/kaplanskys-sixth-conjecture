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

public import LeanK6.Moduli.RootStacks.Ratios.Charts
public import LeanK6.Moduli.RootStacks.Equations.Reduction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

variable {K : Type} [Field K]

namespace Field
variable (q : Data m K)

def domain (i j : Fin m) : Cluster m :=
  univ.filter (fun k => IsUnit (q.den i k j))

def screen (i j k : Fin m) : K := q.read i k j

theorem finite (h : k ∈ domain q i j) : q.Reads i k j (screen q i j k) :=
  reads (mem_filter.mp h).2

theorem at_value {w : K} (h : q.Reads i k j w) :
    k ∈ domain q i j ∧ screen q i j k = w :=
  ⟨mem_filter.mpr ⟨mem_univ _,h.unit⟩,h.read_eq⟩

theorem screen_zero (i j : Fin m) : i ∈ domain q i j ∧ screen q i j i = 0 :=
  at_value q (Reads.zero q i j)

theorem screen_one (h : i ≠ j) : j ∈ domain q i j ∧ screen q i j j = 1 :=
  at_value q (Reads.one q h)

theorem compose (h : i ≠ j) (g : a ≠ b) (ha : a ∈ domain q i j)
    (hb : b ∈ domain q i j) (hk : k ∈ domain q a b) :
    k ∈ domain q i j ∧ screen q i j k =
      screen q i j a + (screen q i j b - screen q i j a) * screen q a b k :=
  at_value q (Reads.compose h g (finite q ha) (finite q hb) (finite q hk))

theorem rebase (h : i ≠ j) (ha : a ∈ domain q i j) (hb : b ∈ domain q i j)
    (d : screen q i j a ≠ screen q i j b) (hk : k ∈ domain q i j) :
    k ∈ domain q a b := by
  have g : a ≠ b := fun e => d (congrArg (screen q i j) e)
  have u := inv_mul_cancel₀ (sub_ne_zero.mpr d.symm)
  exact (at_value q (Reads.rebase h g (finite q ha) (finite q hb) (finite q hk) u)).1

theorem comparable (h : i ≠ j) (g : i ≠ k) :
    k ∈ domain q i j ∨ j ∈ domain q i k := by
  by_cases z : q.den i k j = 0
  · have e := q.coprime i k j
    rw [z,isCoprime_zero_right] at e
    obtain ⟨_,s⟩ := Reads.inverse h g e
    exact .inr (at_value q s).1
  exact .inl (mem_filter.mpr ⟨mem_univ _,isUnit_iff_ne_zero.mpr z⟩)

theorem equal_domain (h : i ≠ j) (ha : a ∈ domain q i j) (hb : b ∈ domain q i j)
    (d : screen q i j a ≠ screen q i j b) : domain q a b = domain q i j := by
  have g : a ≠ b := fun e => d (congrArg (screen q i j) e)
  exact Subset.antisymm (fun _ hk => (compose q h g ha hb hk).1)
    (fun _ hk => (rebase q h ha hb d hk))

theorem separate (h : i ≠ j) (g : a ≠ b) (e : domain q a b = domain q i j) :
    screen q i j a ≠ screen q i j b := by
  have ha := (screen_zero q a b).1
  have hb := (screen_one q g).1
  rw [e] at ha hb
  have hi := (screen_zero q i j).1
  have hj := (screen_one q h).1
  rw [← e] at hi hj
  intro bad
  have u := (compose q h g ha hb hi).2
  have v := (compose q h g ha hb hj).2
  rw [bad,sub_self,zero_mul,add_zero,(screen_zero q i j).2] at u
  rw [bad,sub_self,zero_mul,add_zero,(screen_one q h).2] at v
  exact zero_ne_one (u.trans v.symm)

theorem through (h : i ≠ j) (hk : k ∈ domain q i j) :
    ∃ a, k ≠ a ∧ domain q k a = domain q i j := by
  rcases ne_or_eq (screen q i j k) (screen q i j i) with ne|e
  · exact ⟨i,fun q => ne (congrArg _ q),equal_domain q h hk (screen_zero q i j).1 ne⟩
  have ne : screen q i j k ≠ screen q i j j := by
    rw [e,(screen_zero q i j).2,(screen_one q h).2]
    exact zero_ne_one
  exact ⟨j,fun q => ne (congrArg _ q),equal_domain q h hk (screen_one q h).1 ne⟩

theorem laminar (h : i ≠ j) (g : a ≠ b) (hk : k ∈ domain q i j) (hl : k ∈ domain q a b) :
    domain q i j ⊆ domain q a b ∨ domain q a b ⊆ domain q i j := by
  obtain ⟨p,hp,ep⟩ := through q h hk
  obtain ⟨u,hq,eq⟩ := through q g hl
  rw [← ep,← eq]
  rcases comparable q hp hq with h₂ | h₁
  · exact .inr fun _ hm => (compose q hp hq (screen_zero q k p).1 h₂ hm).1
  · exact .inl fun _ hm => (compose q hq hp (screen_zero q k u).1 h₁ hm).1

theorem smaller (h : i ≠ j) (g : a ≠ b) (le : domain q a b ⊂ domain q i j)
    (hk : k ∈ domain q a b) :
    screen q i j k = screen q i j a := by
  have ha := le.1 (screen_zero q a b).1
  have hb := le.1 (screen_one q g).1
  have same : screen q i j b = screen q i j a := by
    by_contra hn
    exact le.2 (equal_domain q h ha hb (Ne.symm hn)).symm.subset
  rw [(compose q h g ha hb hk).2,same,sub_self,zero_mul,add_zero]

def occurs (S : Cluster m) : Prop := ∃ i j, i ≠ j ∧ domain q i j = S

def choosePoints (S : Cluster m) : Fin m → ℂ :=
  if h : occurs q S then Special.label (screen q h.choose h.choose_spec.choose) else 0

theorem chosen {S : Cluster m} (h : occurs q S) :
    ∃ i j, i ≠ j ∧ domain q i j = S ∧ choosePoints q S = Special.label (screen q i j) := by
  refine ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2,?_⟩
  rw [choosePoints,dite_eq_left h]

def reconstruct : Tree m where
  vertices := univ.filter (occurs q)
  point := choosePoints q
  stable S v := by
    obtain ⟨a,b,ne,rfl,he⟩ := chosen q (mem_filter.mp v).2
    refine ⟨a,(screen_zero q a b).1,b,(screen_one q ne).1,?_⟩
    rw [he]
    apply Special.label_ne
    rw [(screen_zero q a b).2,(screen_one q ne).2]
    exact zero_ne_one
  separates i j g := by
    have v : occurs q (domain q i j) := ⟨i,j,g,rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero q i j).1,(screen_one q g).1,?_⟩
    obtain ⟨a,b,h,e,he⟩ := chosen q v
    rw [he]
    exact Special.label_ne (separate q h g e.symm)
  nested := by
    intro S T u v k hk hl
    obtain ⟨i,j,h,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp v).2
    exact laminar q h g hk hl
  constant := by
    intro S T u v le k l hk hl
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨i,j,h,rfl,he⟩ := chosen q (mem_filter.mp v).2
    rw [he]
    apply Special.label_eq
    rw [smaller q h g le hk,smaller q h g le hl]


theorem fork_domain (g : i ≠ j) : (reconstruct q).Fork (domain q i j) i j := by
  have v : occurs q (domain q i j) := ⟨i,j,g,rfl⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero q i j).1,(screen_one q g).1,?_⟩
  obtain ⟨a,b,h,e,he⟩ := chosen q v
  change choosePoints q _ _ ≠ choosePoints q _ _
  rw [he]
  exact Special.label_ne (separate q h g e.symm)

theorem exists_fits (q : Data m K) : ∃ a : TreeIndex m, q.Fits (tree a) := by
  refine ⟨index (reconstruct q),?_⟩
  intro i j g k h
  rw [tree_join] at h
  change k ∈ (reconstruct q).join i j at h
  rw [(fork_domain q g).join_eq] at h
  exact (mem_filter.mp h).2

end Field

theorem exists_fits_local [IsLocalRing R] (d : Data m R) :
    ∃ a : TreeIndex m, d.Fits (tree a) := by
  obtain ⟨a,h⟩ := Field.exists_fits (d.push (IsLocalRing.residue R))
  refine ⟨a,fun i j ne k t => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  exact (h i j ne k t).ne_zero

theorem local_chart [IsLocalRing R] [Algebra ℂ R] (d : Data m R) :
    ∃ a : TreeIndex m, ∃! q : Coarse (tree a) R, (coordinates q).Rel d := by
  obtain ⟨a,h⟩ := exists_fits_local d
  exact ⟨a,(existsUnique_iff d _).mpr h⟩

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
