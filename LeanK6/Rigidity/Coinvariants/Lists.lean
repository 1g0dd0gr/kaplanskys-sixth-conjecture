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

public import LeanK6.Rigidity.Coinvariants.Unit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

def contents : ∀ m, (pieces C T m).index → Fin (m+1) → ι → ℕ
  | 0, i => fun _ => tally i
  | m+1, i => Fin.cons (tally i.1) (contents m i.2)

theorem total (m : ℕ) (i : (pieces C T m).index) :
    ∑ j, contents C T m i j = tally (rows C T m i) := by
  induction m with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ m h =>
    rw [Fin.sum_univ_succ,contents,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [h]
    exact (funext (tally_append _ _)).symm

theorem nonzero (p : List ι) : tally p ≠ 0 ↔ p ≠ [] := by
  cases p with
  | nil =>
    have h : tally ([] : List ι) = 0 := by ext; simp [tally]
    simp [h]
  | cons i p =>
    refine iff_of_true (fun h => ?_) (List.cons_ne_nil _ _)
    have := congrFun h i
    simp [tally] at this

theorem nonempty (m : ℕ) (i : (pieces C T m).index) :
    (∀ j, contents C T m i j ≠ 0) ↔ alive C T m i := by
  induction m with
  | zero =>
    refine ⟨fun h => (nonzero _).mp (h 0),fun h _ => (nonzero _).mpr h⟩
  | succ m h =>
    rw [contents,Fin.forall_fin_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,h,nonzero,alive]

def Splitting {m : ℕ} (α : ι → ℕ) (β : Fin (m+1) → ι → ℕ) : Prop :=
  (∀ j, β j ≠ 0) ∧ ∑ j, β j = α

theorem is_splitting (m : ℕ) (α : ι → ℕ) (i : (pieces C T m).index) :
    Splitting α (contents C T m i) ↔ hits C T m α i := by
  rw [Splitting,total,nonempty,hits]

variable [Fintype ι]

def listing (b : ι → ℕ) := (∑ i, Multiset.replicate (b i) i).toList

theorem read_listing (b : ι → ℕ) : tally (listing b) = b := by
  funext i
  rw [tally,listing,← Multiset.coe_count,Multiset.coe_toList]
  change Multiset.countAddMonoidHom i _ = _
  rw [map_sum]
  change (∑ j, Multiset.count i (Multiset.replicate (b j) j)) = _
  simp [Multiset.count_replicate]

def choose : ∀ m, (Fin (m+1) → ι → ℕ) → (pieces C T m).index
  | 0, β => listing (β 0)
  | m+1, β => (listing (β 0),choose m (fun j => β j.succ))

theorem read_choice (m : ℕ) (β : Fin (m+1) → ι → ℕ) :
    contents C T m (choose C T m β) = β := by
  induction m with
  | zero =>
    funext j
    rw [show j = 0 from Fin.ext (by omega)]
    exact read_listing (β 0)
  | succ m h =>
    funext j
    cases j using Fin.cases with
    | zero => rw [contents,choose,Fin.cons_zero,read_listing]
    | succ j => rw [contents,choose,Fin.cons_succ,h]

theorem hits_choice {m : ℕ} {α : ι → ℕ} {β : Fin (m+1) → ι → ℕ} (h : Splitting α β) :
    hits C T m α (choose C T m β) := (is_splitting C T m _ _).mp (by rwa [read_choice])

end LeanK6.Divisibility.Coinvariants
end
