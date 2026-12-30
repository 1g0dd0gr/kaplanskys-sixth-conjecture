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

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import LeanK6.InvariantTensors.Contractions.Matchings
public import LeanK6.InvariantTensors.TensorOrbits.Lattice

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

abbrev Mixed (k : Type*) [Field k] {I : Type*} (V : I → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (s t : List I) :=
  (⨂[k] a : Fin t.length, V (t.get a)) ⊗[k] (⨂[k] a : Fin s.length, Dual k (V (s.get a)))

variable {I J k : Type*} [Field k] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {d : I → ℕ}

abbrev SetOfBases (k : Type*) [Field k] {I : Type*} (d : I → ℕ) (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :=
  ∀ i, Basis (Fin (d i)) k (V i)

def simple (s t : List I) (x : ∀ a : Fin t.length, V (t.get a))
    (f : ∀ a : Fin s.length, Dual k (V (s.get a))) : Mixed k V s t :=
  PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k f

def basis (b : SetOfBases k d V) (s t : List I) :
    Basis (WordIndex d t × WordIndex d s) k (Mixed k V s t) :=
  (Basis.piTensorProduct (fun a : Fin t.length => b (t.get a))).tensorProduct
    (Basis.piTensorProduct (fun a : Fin s.length => (b (s.get a)).dualBasis))

theorem basis_apply (b : SetOfBases k d V) (s t : List I) (q : WordIndex d t × WordIndex d s) :
    basis b s t q = simple s t (fun i => b _ (q.1 i)) (fun i => (b _).dualBasis (q.2 i)) := by
  rw [basis,Basis.tensorProduct_apply',Basis.piTensorProduct_apply,Basis.piTensorProduct_apply]
  rfl

theorem repr_simple (b : SetOfBases k d V) (s t : List I) (x : ∀ a : Fin t.length, V (t.get a))
    (f : ∀ a : Fin s.length, Dual k (V (s.get a))) (q : WordIndex d t × WordIndex d s) :
    (basis b s t).repr (simple s t x f) q =
      (∏ i, (b _).repr (x i) (q.1 i)) * (∏ i, f i (b _ (q.2 i))) := by
  rcases q with ⟨a,c⟩
  rw [basis,simple,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm,
    Basis.piTensorProduct_repr_tprod_apply,Basis.piTensorProduct_repr_tprod_apply]
  simp only [Basis.dualBasis_repr]

def coordinates (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) : Coefficient d s t → k :=
  fun y => (basis b (s y.1) (t y.1)).repr (x y.1) y.2

def tensor (b : SetOfBases k d V) (s t : J → List I) (a : Coefficient d s t → k) :
    ∀ j, Mixed k V (s j) (t j) :=
  fun j => (basis b (s j) (t j)).equivFun.symm (fun q => a ⟨j,q⟩)

@[simp] theorem coordinates_tensor (b : SetOfBases k d V) (s t : J → List I)
    (a : Coefficient d s t → k) : coordinates b s t (tensor b s t a) = a := by
  funext y
  exact congrFun ((basis b (s y.1) (t y.1)).equivFun.apply_symm_apply
    (fun q => a ⟨y.1,q⟩)) y.2

@[simp] theorem tensor_coordinates (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) : tensor b s t (coordinates b s t x) = x := by
  funext j
  exact (basis b (s j) (t j)).equivFun.symm_apply_apply (x j)

end LeanK6.Divisibility.TensorLattice
end
