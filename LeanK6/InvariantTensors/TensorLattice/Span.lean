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

public import LeanK6.InvariantTensors.TensorLattice.Mixed

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.TensorLattice
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField Module
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

variable (O : ValuationSubring k)

section Space
variable {A R : Type*} [AddCommMonoid A] [Module k A]

def lattice [Module O A] (b : Basis R k A) : Submodule O A :=
  Submodule.span O (Set.range b)

theorem mem_lattice [Module O A] [IsScalarTower O k A] [Fintype R] (b : Basis R k A) (x : A) :
    x ∈ lattice O b ↔ ∀ u, b.repr x u ∈ O := by
  classical
  constructor
  · intro hx u
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a,rfl⟩
      rw [Basis.repr_self_apply]
      split
      · exact one_mem _
      · exact zero_mem _
    | zero => simp
    | add x y _ _ a b' => rw [map_add,add_apply]; exact add_mem a b'
    | smul a x _ h =>
      rw [← IsScalarTower.algebraMap_smul k,map_smul,smul_apply,smul_eq_mul]
      exact mul_mem a.property h
  intro h
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  let c : O := ⟨b.repr x i,h i⟩
  change algebraMap O k c • b i ∈ _
  rw [IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def dualLattice [Module O A] (L : Submodule O A) : Submodule O (Dual k A) where
  carrier := {f | ∀ v ∈ L, f v ∈ O}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun h g v hv => add_mem (h v hv) (g v hv)
  smul_mem' := fun c _ h v hv => mul_mem c.property (h v hv)

theorem dual_lattice [Module O A] [IsScalarTower O k A] [Fintype R] [DecidableEq R]
    (b : Basis R k A) : dualLattice O (lattice O b) = lattice O b.dualBasis := by
  ext f
  rw [mem_lattice]
  constructor
  · intro h u
    rw [Basis.dualBasis_repr]
    exact h _ (Submodule.subset_span (Set.mem_range_self u))
  intro h v hv
  rw [← b.sum_repr v,map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_mem ((mem_lattice O b v).mp hv i) ((b.dualBasis_repr f i) ▸ h i)

end Space

def family (b : SetOfBases k d V) : ∀ i, Submodule O (V i) :=
  fun i => lattice O (b i)

def mixedLattice (L : ∀ i, Submodule O (V i)) (s t : List I) : Submodule O (Mixed k V s t) :=
  Submodule.span O {z | ∃ (x : ∀ a : Fin t.length, V (t.get a))
      (f : ∀ a : Fin s.length, Dual k (V (s.get a))),
    (∀ a, x a ∈ L _) ∧ (∀ a, f a ∈ dualLattice O (L _)) ∧ z = simple s t x f}

theorem mixed_lattice (b : SetOfBases k d V) (s t : List I) :
    mixedLattice O (family O b) s t = lattice O (basis b s t) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨x,f,hx,hf,rfl⟩
    apply (mem_lattice O _ _).mpr
    intro q
    rw [repr_simple]
    refine mul_mem (prod_mem fun i _ => (mem_lattice O (b _) _).mp (hx i) _) ?_
    exact prod_mem fun i _ => hf i _ (Submodule.subset_span (Set.mem_range_self _))
  apply Submodule.span_le.mpr
  rintro z ⟨q,rfl⟩
  apply Submodule.subset_span
  refine ⟨_,_,?_,?_,basis_apply b s t q⟩
  · exact fun i => Submodule.subset_span (Set.mem_range_self _)
  intro i
  rw [family,dual_lattice]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem member_iff (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) :
    (∀ j, x j ∈ mixedLattice O (family O b) (s j) (t j)) ↔
      ∀ y, coordinates b s t x y ∈ O := by
  simp only [mixed_lattice,mem_lattice,coordinates]
  exact ⟨fun h y => h y.1 y.2,fun h j q => h ⟨j,q⟩⟩

end LeanK6.Divisibility.TensorLattice
end
