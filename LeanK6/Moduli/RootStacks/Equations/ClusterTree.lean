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

public import LeanK6.Moduli.RootStacks.Equations.Residue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {K : Type} [Field K]

open IsLocalRing Finset

namespace Special
variable (q : Coarse T K) (O : ValuationSubring K) {i j k a b : Fin m}


def code {E : Type} (f : Fin m → E) (x : E) : ℂ :=
  if h : ∃ i, f i = x then (h.choose.val : ℂ) else 0

def label {E : Type} (f : Fin m → E) (i : Fin m) := code f (f i)

theorem label_eq {E : Type} {f : Fin m → E} (h : f i = f j) : label f i = label f j :=
  congrArg (code f) h

theorem label_ne {E : Type} {f : Fin m → E} (h : f i ≠ f j) : label f i ≠ label f j := by
  have a : ∃ k, f k = f i := ⟨i,rfl⟩
  have b : ∃ k, f k = f j := ⟨j,rfl⟩
  intro e
  rw [label,label,code,code,dite_eq_left a,dite_eq_left b] at e
  have s : a.choose = b.choose := Fin.ext (Nat.cast_injective e)
  exact h (a.choose_spec.symm.trans ((congrArg f s).trans b.choose_spec))

variable [Algebra ℂ K]

theorem equal_domain (h : i ≠ j) (ha : a ∈ domain q O i j) (hb : b ∈ domain q O i j)
    (d : screen q O i j a ≠ screen q O i j b) : domain q O a b = domain q O i j := by
  have g : a ≠ b := fun e => d (congrArg (screen q O i j) e)
  exact Subset.antisymm (fun _ hk => (compose q O h g ha hb hk).1)
    (fun _ hk => (rebase q O h ha hb d hk))

theorem separate (h : i ≠ j) (g : a ≠ b) (e : domain q O a b = domain q O i j) :
    screen q O i j a ≠ screen q O i j b := by
  have ha := (screen_zero q O a b).1
  have hb := (screen_one q O g).1
  rw [e] at ha hb
  have hi := (screen_zero q O i j).1
  have hj := (screen_one q O h).1
  rw [← e] at hi hj
  intro bad
  have u := (compose q O h g ha hb hi).2
  have v := (compose q O h g ha hb hj).2
  rw [bad,sub_self,zero_mul,add_zero,(screen_zero q O i j).2] at u
  rw [bad,sub_self,zero_mul,add_zero,(screen_one q O h).2] at v
  exact zero_ne_one (u.trans v.symm)

theorem through (h : i ≠ j) (hk : k ∈ domain q O i j) :
    ∃ a, k ≠ a ∧ domain q O k a = domain q O i j := by
  rcases ne_or_eq (screen q O i j k) (screen q O i j i) with ne|e
  · exact ⟨i,fun q => ne (congrArg _ q),equal_domain q O h hk (screen_zero q O i j).1 ne⟩
  have ne : screen q O i j k ≠ screen q O i j j := by
    rw [e,(screen_zero q O i j).2,(screen_one q O h).2]
    exact zero_ne_one
  exact ⟨j,fun q => ne (congrArg _ q),equal_domain q O h hk (screen_one q O h).1 ne⟩

theorem laminar (h : i ≠ j) (g : a ≠ b) (hk : k ∈ domain q O i j) (hl : k ∈ domain q O a b) :
    domain q O i j ⊆ domain q O a b ∨ domain q O a b ⊆ domain q O i j := by
  obtain ⟨p,hp,ep⟩ := through q O h hk
  obtain ⟨u,hq,eq⟩ := through q O g hl
  rw [← ep,← eq]
  rcases comparable q O hp hq with h₂ | h₁
  · exact .inr fun _ hm => (compose q O hp hq (screen_zero q O k p).1 h₂ hm).1
  · exact .inl fun _ hm => (compose q O hq hp (screen_zero q O k u).1 h₁ hm).1

theorem smaller (h : i ≠ j) (g : a ≠ b) (le : domain q O a b ⊂ domain q O i j)
    (hk : k ∈ domain q O a b) :
    screen q O i j k = screen q O i j a := by
  have ha := le.1 (screen_zero q O a b).1
  have hb := le.1 (screen_one q O g).1
  have same : screen q O i j b = screen q O i j a := by
    by_contra hn
    exact le.2 (equal_domain q O h ha hb (Ne.symm hn)).symm.subset
  rw [(compose q O h g ha hb hk).2,same,sub_self,zero_mul,add_zero]

def occurs (S : Cluster m) : Prop := ∃ i j, i ≠ j ∧ domain q O i j = S

def choosePoints (S : Cluster m) : Fin m → ℂ :=
  if h : occurs q O S then label (screen q O h.choose h.choose_spec.choose) else 0

omit [Algebra ℂ K] in
theorem chosen {S : Cluster m} (h : occurs q O S) :
    ∃ i j, i ≠ j ∧ domain q O i j = S ∧ choosePoints q O S = label (screen q O i j) := by
  refine ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2,?_⟩
  rw [choosePoints,dite_eq_left h]

def reconstruct : Tree m where
  vertices := univ.filter (occurs q O)
  point := choosePoints q O
  stable S v := by
    obtain ⟨a,b,ne,rfl,he⟩ := chosen q O (mem_filter.mp v).2
    refine ⟨a,(screen_zero q O a b).1,b,(screen_one q O ne).1,?_⟩
    rw [he]
    apply label_ne
    rw [(screen_zero q O a b).2,(screen_one q O ne).2]
    exact zero_ne_one
  separates i j g := by
    have v : occurs q O (domain q O i j) := ⟨i,j,g,rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero q O i j).1,(screen_one q O g).1,?_⟩
    obtain ⟨a,b,h,e,he⟩ := chosen q O v
    rw [he]
    exact label_ne (separate q O h g e.symm)
  nested := by
    intro S T u v k hk hl
    obtain ⟨i,j,h,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp v).2
    exact laminar q O h g hk hl
  constant := by
    intro S T u v le k l hk hl
    obtain ⟨a,b,g,rfl⟩ := (mem_filter.mp u).2
    obtain ⟨i,j,h,rfl,he⟩ := chosen q O (mem_filter.mp v).2
    rw [he]
    apply label_eq
    rw [smaller q O h g le hk,smaller q O h g le hl]


theorem fork_domain (g : i ≠ j) : (reconstruct q O).Fork (domain q O i j) i j := by
  have v : occurs q O (domain q O i j) := ⟨i,j,g,rfl⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _,v⟩,(screen_zero q O i j).1,(screen_one q O g).1,?_⟩
  obtain ⟨a,b,h,e,he⟩ := chosen q O v
  change choosePoints q O _ _ ≠ choosePoints q O _ _
  rw [he]
  exact label_ne (separate q O h g e.symm)


end Special

end LeanK6.Divisibility.RootAlgebra
end
