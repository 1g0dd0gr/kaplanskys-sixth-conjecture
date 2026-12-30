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

public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-! # The countable language of typed words, including ordered finite sums -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust

inductive W (S : Type) where
  | atom (a : S)
  | unit
  | tensor (x y : W S)
  | dual (x : W S)
  | sum {m : ℕ} (u : Fin m → W S)

namespace W
variable {S : Type}

def level (S : Type) : ℕ → Set (W S)
  | 0 => Set.range atom ∪ {unit}
  | n+1 =>
    let D := level S n
    D ∪ Set.range (fun i : D => dual i.val) ∪
        Set.range (fun i : D × D => tensor i.1.val i.2.val) ∪
        ⋃ m : ℕ, Set.range (fun u : Fin m → D => sum fun i => (u i).val)

theorem level_countable [Countable S] (n : ℕ) : (level S n).Countable := by
  induction n with
  | zero => exact (Set.countable_range _).union (Set.countable_singleton _)
  | succ n ih =>
    haveI : Countable (level S n) := ih.to_subtype
    exact ((ih.union (Set.countable_range _)).union (Set.countable_range _)).union
      (Set.countable_iUnion fun _ => Set.countable_range _)

theorem mono : Monotone (level S) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl (Or.inl (Or.inl h))

theorem belongs (x : W S) : ∃ n, x ∈ level S n := by
  induction x with
  | atom a => exact ⟨0,Or.inl ⟨a,rfl⟩⟩
  | unit => exact ⟨0,Or.inr rfl⟩
  | tensor x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨max n m + 1,Or.inl (Or.inr ⟨(⟨x,mono (le_max_left _ _) hn⟩,
      ⟨y,mono (le_max_right _ _) hm⟩),rfl⟩)⟩
  | dual x hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n+1,Or.inl (Or.inl (Or.inr ⟨⟨x,hn⟩,rfl⟩))⟩
  | @sum m u ih =>
    choose n hn using ih
    refine ⟨Finset.univ.sup n + 1,Or.inr (Set.mem_iUnion.mpr ⟨m,?_⟩)⟩
    exact ⟨fun i => ⟨u i,mono (Finset.le_sup (f := n) (Finset.mem_univ i)) (hn i)⟩,rfl⟩

instance [Countable S] : Countable (W S) := by
  have h : (Set.univ : Set (W S)) ⊆ ⋃ n, level S n :=
    fun x _ => Set.mem_iUnion.mpr (belongs x)
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion level_countable).mono h)

open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Flag.TensorSlots

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (L : S → Letter.{0} t (read b))

def obj (hb : Fits b t) : W S → Letter.{0} t (read b)
  | atom a => L a
  | unit => Simple.unit b hb
  | tensor x y => Simple.tensor b hb (obj hb x) (obj hb y)
  | dual x => Simple.dual b hb hs (obj hb x)
  | sum u => State.sumWord (fun i => obj hb (u i))

def form (hb : Fits b t) : (x : W S) → Form b hb (obj hs L hb x)
  | atom a => .atom (L a)
  | unit => .unit
  | tensor x y => (form hb x).tensor (form hb y)
  | dual x => (form hb x).dual hs
  | sum u => .sum (fun i => form hb (u i))

end W
end LeanK6.Exhaust
