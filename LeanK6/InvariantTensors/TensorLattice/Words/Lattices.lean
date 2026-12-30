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

public import LeanK6.InvariantTensors.TensorLattice.Words.Coordinates
public import LeanK6.InvariantTensors.TensorLattice.Span

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open TensorLattice

local notation "O" => integers p

section
variable {I J R A B C : Type} [Fintype I] [Fintype J] [Fintype R]
  [AddCommGroup A] [Module (PadicAlgCl p) A] [Module (integers p) A] [IsScalarTower (integers p) (PadicAlgCl p) A]
  [AddCommGroup B] [Module (PadicAlgCl p) B] [Module (integers p) B] [IsScalarTower (integers p) (PadicAlgCl p) B]
  [AddCommGroup C] [Module (PadicAlgCl p) C] [Module (integers p) C] [IsScalarTower (integers p) (PadicAlgCl p) C]
  (a : Basis I (PadicAlgCl p) A) (b' : Basis J (PadicAlgCl p) B) (c : Basis R (PadicAlgCl p) C)

omit [Fintype I] [IsScalarTower (integers p) (PadicAlgCl p) A] in
theorem vector_mem (i : I) : a i ∈ lattice O a :=
  Submodule.subset_span (Set.mem_range_self i)

theorem bilinear (f : A →ₗ[k] B →ₗ[k] C)
    (h : ∀ i j l, c.repr (f (a i) (b' j)) l ∈ O) :
    ∀ x ∈ lattice O a, ∀ y ∈ lattice O b', f x y ∈ lattice O c := by
  intro x hx y hy
  apply (mem_lattice O _ _).mpr
  intro l
  change c.coord l (f x y) ∈ O
  rw [← a.sum_repr x,← b'.sum_repr y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine sum_mem fun j _ => mul_mem ((mem_lattice O _ _).mp hy j) ?_
  exact sum_mem fun i _ => mul_mem ((mem_lattice O _ _).mp hx i) (h i j l)

theorem pairing_mem (f : A →ₗ[k] B →ₗ[k] k) (h : ∀ i j, f (a i) (b' j) ∈ O) :
    ∀ x ∈ lattice O a, ∀ y ∈ lattice O b', f x y ∈ O := by
  intro x hx y hy
  rw [← a.sum_repr x,← b'.sum_repr y]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine sum_mem fun j _ => mul_mem ((mem_lattice O _ _).mp hy j) ?_
  exact sum_mem fun i _ => mul_mem ((mem_lattice O _ _).mp hx i) (h i j)

omit [IsScalarTower (integers p) (PadicAlgCl p) A] in
theorem inverse_mem [DecidableEq I] (e : B ≃ₗ[k] Dual k A) (s : k)
    (h : ∀ i j, s * b'.repr (e.symm (a.coord i)) j ∈ O) (y : B)
    (hy : ∀ x ∈ lattice O a, e y x ∈ O) : s • y ∈ lattice O b' := by
  apply (mem_lattice O _ _).mpr
  intro j
  have eq : y = e.symm (∑ i, (e y) (a i) • a.coord i) := by
    suffices hf : (∑ i, (e y) (a i) • a.coord i) = e y by rw [hf,e.symm_apply_apply]
    simpa only [Basis.dualBasis_repr,show ∀ i, a.dualBasis i = a.coord i from
      fun i => LinearMap.ext fun x => a.dualBasis_apply i x]
      using a.dualBasis.sum_repr (e y)
  change b'.coord j (s • y) ∈ O
  rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  exact mul_mem (hy _ (vector_mem a i)) (h i j)

end

def small (g : Stage T) (u v : Plain S) := lattice O (basis T g u v)
def large (g : Stage T) (u v : W S) := lattice O (T.basis (expand T g) u v)

theorem mem_large (g : Stage T) (u v : W S) (f : T.hom u v) :
    f ∈ large T g u v ↔ ∀ i j, (blocks T u).block (blocks T v) i j f ∈
      small T g ((blocks T u).part i) ((blocks T v).part j) := by
  simp only [large,small,mem_lattice]
  constructor
  · intro h i j l
    rw [← repr_expand]
    exact h _
  intro h x
  obtain ⟨⟨i,j,l⟩,rfl⟩ := ((blocks T u).number (blocks T v) g).surjective x
  rw [repr_expand]
  exact h i j l

theorem large_insert (g : Stage T) (u v : W S) (i : (blocks T u).I) (j : (blocks T v).I)
    (a : (blocks T u).piece (blocks T v) i j)
    (ha : a ∈ small T g ((blocks T u).part i) ((blocks T v).part j)) :
    (blocks T u).insert (blocks T v) i j a ∈ large T g u v := by
  rw [mem_large]
  intro x y
  by_cases h : x = i ∧ y = j
  · obtain ⟨rfl,rfl⟩ := h
    rw [Blocks.block_insert]
    exact ha
  rw [Blocks.block_insert_off _ _ _ _ _ _ _ (not_and_or.mp h)]
  exact zero_mem _

end LeanK6.Divisibility.SimpleWords
