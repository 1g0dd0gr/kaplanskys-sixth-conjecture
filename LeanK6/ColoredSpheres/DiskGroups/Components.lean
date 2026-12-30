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

public import LeanK6.ColoredSpheres.DiskGroups.Loops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8200
set_option maxRecDepth 5300

namespace Divisibility.InvariantHomology.DiskModel
open Module Coalgebra HopfAlgebra TensorProduct DirectSum
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open scoped TensorProduct

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {I : Type w} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "U" => fun p => Label.X (wordOf C p)

open DiskBraids LeanK6.PeriodMaps.FourFaces LeanK6.PeriodMaps.Selection

variable [Fintype I]

theorem ordered (α : I → ℕ) : ∃ p : List I, tally p = α := by
  let m : Multiset I := ∑ i, Multiset.replicate (α i) i
  refine ⟨m.toList,funext fun i => ?_⟩
  rw [tally,← Multiset.coe_count,Multiset.coe_toList]
  change Multiset.count i (Finset.univ.val.map fun j => Multiset.replicate (α j) j).sum = _
  rw [Multiset.count_sum]
  change (∑ j, Multiset.count i (Multiset.replicate (α j) j)) = _
  simp [Multiset.count_replicate]

theorem size (p : List I) : ∑ i, tally p i = p.length := by
  induction p with
  | nil => simp [tally]
  | cons i p ih =>
    simp only [tally,List.count_cons,beq_iff_eq,Finset.sum_add_distrib,List.length_cons] at *
    simp [ih]

variable [CharZero k]

abbrev component (α : I → ℕ) := fiber (letters C T) α

omit [CharZero k] in
theorem single_component (p : List I) (x : U p) :
    single C T p x ∈ component C T (tally p) :=
  fun t => scale_single C T t p x

theorem component_range (p : List I) :
    component C T (tally p) = LinearMap.range (single C T p) := by
  refine le_antisymm ?_ ?_
  · intro x h
    rw [← take_eq (letters C T) (tally p) x h]
    clear h
    induction x using disk_ind C T with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | of q x =>
      by_cases hp : tally p = tally q
      · obtain ⟨f,hf⟩ := walk_of_perm C T (tally_perm.mp hp.symm)
        rw [← single_move C T hf,take_eq _ _ _ (single_component C T p _)]
        exact ⟨_,rfl⟩
      · rw [take_ne _ _ _ hp (single_component C T q x)]
        exact Submodule.zero_mem _
  · rintro _ ⟨x,rfl⟩
    exact single_component C T p x

def coinvariants (p : List I) :
    (U p ⧸ differences C T p) ≃ₗ[k] component C T (tally p) :=
  (Submodule.quotEquivOfEq _ _ (single_kernel C T p).symm).trans
    ((single C T p).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (component_range C T p).symm))

theorem coinvariants_mk (p : List I) (x : U p) :
    (coinvariants C T p ((differences C T p).mkQ x)).val = single C T p x := rfl

theorem representative (p : List I) {x : DiskAlg C T} (hx : x ∈ component C T (tally p)) :
    ∃ y, single C T p y = x := by
  obtain ⟨z,h⟩ := (coinvariants C T p).surjective ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (differences C T p).mkQ_surjective z
  exact ⟨y,(coinvariants_mk C T p y).symm.trans (congrArg Subtype.val h)⟩

theorem component_zero : component C T 0 = 1 := by
  rw [show (0 : I → ℕ) = tally [] by ext i; simp [tally]]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a,rfl⟩ := representative C T [] hx
    rw [single_empty]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    rw [← single_empty]
    exact single_component C T [] a

theorem component_mul (α β : I → ℕ) :
    component C T α * component C T β = component C T (α + β) := by
  obtain ⟨p,rfl⟩ := ordered α
  obtain ⟨q,rfl⟩ := ordered β
  rw [show tally p + tally q = tally (p ++ q) from (funext (tally_append p q)).symm]
  refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
  · intro x hx y hy
    obtain ⟨x,rfl⟩ := representative C T p hx
    obtain ⟨y,rfl⟩ := representative C T q hy
    rw [single_mul]
    exact single_component C T _ _
  · intro z hz
    obtain ⟨x,rfl⟩ := representative C T (p ++ q) hz
    obtain ⟨w,rfl⟩ := (joinOf C p q).surjective x
    clear hz
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
    | tmul x y =>
      rw [← single_mul]
      exact Submodule.mul_mem_mul (single_component C T p x) (single_component C T q y)

theorem ordered_product (l : List (I → ℕ)) :
    (l.map (component C T)).prod = component C T l.sum := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,List.sum_nil,component_zero]
  | cons a l ih => rw [List.map_cons,List.prod_cons,List.sum_cons,ih,component_mul]

theorem component_letter (i : I) :
    component C T (tally [i]) = LinearMap.range (atom C T i) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y,rfl⟩ := representative C T [i] hx
    obtain ⟨z,rfl⟩ := (TensorProduct.rid k (C i).X).symm.surjective y
    exact ⟨z,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact single_component C T [i] _

theorem component_ordered (p : List I) :
    component C T (tally p) = (p.map fun i => LinearMap.range (atom C T i)).prod := by
  let t : I → I → ℕ := fun i => tally [i]
  have eq : (p.map t).sum = tally p := by
    induction p with
    | nil => ext; simp [tally]
    | cons i p ih =>
      rw [List.map_cons,List.sum_cons,ih]
      exact (funext (tally_append [i] p)).symm
  rw [← eq,← ordered_product,List.map_map]
  simp only [Function.comp_def,t,component_letter]

theorem component_bound (α : I → ℕ) :
    component C T α ≤ atoms C T ^ (∑ i, α i) := by
  obtain ⟨p,rfl⟩ := ordered α
  rw [component_ordered,size]
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul' (le_iSup (fun i => LinearMap.range (atom C T i)) i) ih

end Divisibility.InvariantHomology.DiskModel
end
