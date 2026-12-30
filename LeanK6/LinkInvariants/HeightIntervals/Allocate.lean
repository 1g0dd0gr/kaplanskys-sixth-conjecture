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

public import LeanK6.LinkInvariants.HeightIntervals.Center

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

open Finset
variable {Y : Vertex C n → ℝ} {K L q : Vertex C n → ℤ}

theorem distribute (hn : 3 ≤ n) (a : Fin n → ℤ) (h : ∑ i, a i = 0) :
    ∃ f : Fin n → ℤ, ∀ i, f i - f (i-1) = a i := by
  let g (i : ℕ) := a ⟨i % n,Nat.mod_lt _ (NeZero.pos n)⟩
  have hg (i : Fin n) : g i.val = a i := congrArg a (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have sum : ∑ j ∈ range n, g j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hg,h]
  refine ⟨fun i => ∑ j ∈ range (i.val+1), g j, fun i => ?_⟩
  dsimp only
  by_cases e : i = 0
  · subst i
    have one : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    have p : ((0 : Fin n) - 1).val + 1 = n := by
      rw [Fin.val_sub,Fin.val_zero,one,add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [p,sum,sum_range_succ,hg,sub_zero,Fin.val_zero,sum_range_zero,zero_add]
  rw [sum_range_succ,hg,Fin.val_sub_one_of_ne_zero e,Nat.sub_add_cancel (by
    have : i.val ≠ 0 := by simpa using e
    omega)]
  abel

theorem sum_placed (Y : Vertex C n → ℝ) (K : Vertex C n → ℤ) (c : C) :
    ∑ i, placed (cycle C n) Y K (c,i) = ∑ i, K (c,i) := by
  let a := fun i : Fin n => if LinkPosition.up (cycle C n) Y (c,i) then 0 else K (c,i)
  have sub : ∑ i : Fin n, a (i-1) = ∑ i, a i := (Equiv.subRight (1 : Fin n)).sum_comp a
  simp only [placed,cycle_pred,Finset.sum_add_distrib]
  rw [sub,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold a;split <;> simp

theorem allocate (hn : 3 ≤ n) (Y : Vertex C n → ℝ)
    (amount : ∀ c, ∑ i, L (c,i) - ∑ i, K (c,i) = ∑ i, q (c,i)) :
    ∃ A, ∀ v, Balance (cycle C n) Y K L A q v := by
  let a (c : C) (i : Fin n) := placed (cycle C n) Y L (c,i) -
    placed (cycle C n) Y K (c,i) - q (c,i)
  have e (c : C) : ∑ i, a c i = 0 := by
    simp only [a,Finset.sum_sub_distrib,sum_placed,amount,sub_self]
  choose f hf using fun c => distribute hn _ (e c)
  let p (v : Vertex C n) := f v.1 v.2
  refine ⟨flux (cycle C n) Y p,?_⟩
  rintro ⟨c,i⟩
  have inv (v : Vertex C n) : flux (cycle C n) Y (flux (cycle C n) Y p) v = p v := by
    unfold flux
    split <;> simp
  rw [Balance,inv,inv,cycle_pred]
  exact hf c i

end LeanK6.Divisibility.Slabs
end

