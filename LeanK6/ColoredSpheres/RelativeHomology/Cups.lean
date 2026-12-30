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

public import LeanK6.ColoredSpheres.RelativeHomology.NormalizedAveraging
public import LeanK6.ColoredSpheres.RelativeHomology.Lists
public import LeanK6.ColoredSpheres.RibbonOperators.Suffix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Appending colored cups to invariant words by linear algebra without a semisimplicity
hypothesis on the braid actions.
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.PeriodMaps.Padding
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.TraceBounds.AntipodeTrace LeanK6.GroundField InvariantIntegral FourFaces
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

section
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]

theorem dual_vector {y : Y} (hy : y ≠ 0) : ∃ f : Dual k Y, f y = 1 := by
  let i := LinearMap.toSpanSingleton k Y y
  have hi : LinearMap.ker i = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    exact (smul_eq_zero.mp (show t • y = 0 from ht)).resolve_right hy
  obtain ⟨f,hf⟩ := i.exists_leftInverse_of_injective hi
  refine ⟨f,?_⟩
  simpa only [LinearMap.comp_apply,LinearMap.id_apply,i,LinearMap.toSpanSingleton_apply,one_smul]
    using LinearMap.congr_fun hf 1

def squeeze (X : Type*) [AddCommGroup X] [Module k X] (f : Dual k Y) :
    X ⊗[k] Y →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap.comp (f.lTensor X)

theorem squeeze_apply (f : Dual k Y) (x : X) (y : Y) :
    squeeze X f (x ⊗ₜ[k] y) = f y • x := by
  rw [squeeze,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul]

theorem tensor_nonzero {x : X} {y : Y} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨f,hf⟩ := dual_vector (k:=k) hy
  intro h
  apply hx
  simpa only [squeeze_apply,hf,one_smul,map_zero] using congrArg (squeeze X f) h
end

variable (p q : List I)

def cup (x : invSpace (A p)) (y : invSpace (A q)) : invSpace (A (p++q)) :=
  onInv _ _ (joinOf C p q).toLinearMap (join_equiv C p q)
    ⟨x.val ⊗ₜ[k] y.val,tensor_inv _ _ x.property y.property⟩

theorem cup_val (x : invSpace (A p)) (y : invSpace (A q)) :
    (cup C p q x y).val = joinOf C p q (x.val ⊗ₜ[k] y.val) := rfl

def HasCup : Prop := ∃ x : invSpace (A p), x ≠ 0

theorem cup_empty : HasCup C [] := by
  let x : invSpace (A []) := ⟨(1:k),fun _ => rfl⟩
  refine ⟨x,fun h => one_ne_zero (α:=k) ?_⟩
  exact congrArg Subtype.val h

theorem cup_append (hp : HasCup C p) (hq : HasCup C q) : HasCup C (p++q) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  refine ⟨cup C p q x y,fun h => ?_⟩
  have hz : joinOf C p q (x.val ⊗ₜ[k] y.val) = 0 := congrArg Subtype.val h
  exact tensor_nonzero (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h))
    ((joinOf C p q).map_eq_zero_iff.mp hz)

variable [DecidableEq I]

theorem cup_abundant (partners : ∀ i : I, ∃ j, HasCup C [i,j]) (m : ℕ) (s : Finset I) :
    ∃ q : List I, HasCup C q ∧ ∀ i ∈ s, m ≤ tally q i := by
  induction m with
  | zero => exact ⟨[],cup_empty C,fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨p,hp,h⟩ := ih
    have add : ∀ t : Finset I, ∃ q : List I, HasCup C q ∧ ∀ i ∈ t, 1 ≤ tally q i := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨[],cup_empty C, by simp⟩
      | @insert i t _ ih =>
        obtain ⟨j,hj⟩ := partners i
        obtain ⟨q,hq,h⟩ := ih
        refine ⟨[i,j]++q,cup_append C _ _ hj hq,?_⟩
        intro l hl
        rw [tally_append]
        rcases Finset.mem_insert.mp hl with rfl | ht
        · have hh : 1 ≤ tally [l,j] l := by simp [tally]
          omega
        · have := h _ ht
          omega
    obtain ⟨q,hq,h'⟩ := add s
    refine ⟨p++q,cup_append C p q hp hq,fun i hi => ?_⟩
    rw [tally_append]
    exact Nat.add_le_add (h i hi) (h' i hi)

end LeanK6.PeriodMaps.Padding
