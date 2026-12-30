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

open TensorContractions
variable {r : ℕ} {s t : J → List I} {j : Fin r → J}

def contractionIn (b : SetOfBases k d V) (M : Matching s t j) :
    (∀ l, Mixed k V (s (j l)) (t (j l))) →ₘₗ[k] k :=
  ∑ w : Values d t j, (MultilinearMap.mkPiAlgebra k (Fin r) k).compLinearMap
    (fun i => (basis b (s (j i)) (t (j i))).coord ((splitPorts d s t j).symm (w,M.transfer w) i))

theorem contractionIn_apply (b : SetOfBases k d V) (M : Matching s t j)
    (x : ∀ l, Mixed k V (s (j l)) (t (j l))) :
    contractionIn b M x =
      ∑ w : Values d t j, ∏ i, (basis b (s (j i)) (t (j i))).repr (x i)
        ((splitPorts d s t j).symm (w,M.transfer w) i) := by
  rw [contractionIn,sum_apply]
  rfl

def moveVector {i l : I} (h : l = i) (x : V i) : V l := h.symm ▸ x

theorem evaluation (b : SetOfBases k d V) {i l : I} (h : l = i) (x : V i)
    (f : Dual k (V l)) : f (moveVector h x) =
      ∑ a, (b i).repr x a * f (b l (finCongr (congrArg d h.symm) a)) := by
  subst l
  have H := congrArg f ((b i).sum_repr x)
  rw [map_sum] at H
  simp only [map_smul,smul_eq_mul] at H
  exact H.symm

theorem transfer_eq (M : Matching s t j) (w : Values d t j) (z : Port t j) :
    M.transfer w (M.pair z) = finCongr (congrArg d (M.preserves z).symm) (w z) := by
  apply Fin.ext
  change (w (M.pair.symm (M.pair z))).val = (w z).val
  rw [M.pair.symm_apply_apply]

def factors (s t : J → List I) (j : Fin r → J) (x : ∀ z : Port t j, V (label t j z))
    (f : ∀ z : Port s j, Dual k (V (label s j z))) :
    ∀ l, Mixed k V (s (j l)) (t (j l)) :=
  fun l => simple _ _ (fun a => x ⟨l,a⟩) (fun a => f ⟨l,a⟩)

theorem contractionIn_simple (b : SetOfBases k d V) (M : Matching s t j)
    (x : ∀ z : Port t j, V (label t j z)) (f : ∀ z : Port s j, Dual k (V (label s j z))) :
    contractionIn b M (factors s t j x f) =
      ∏ z, f (M.pair z) (moveVector (M.preserves z) (x z)) := by
  classical
  let eval := fun (z : Port t j) (a : Fin (d (label t j z))) =>
    (b _).repr (x z) a * f (M.pair z) (b _ (finCongr (congrArg d (M.preserves z).symm) a))
  have e : ∀ z, f (M.pair z) (moveVector (M.preserves z) (x z)) = ∑ i, eval z i :=
    fun z => evaluation b (M.preserves z) (x z) (f _)
  simp only [e, Fintype.prod_sum, contractionIn_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  let a := fun z : Port t j => (b _).repr (x z) (w z)
  let c := fun z : Port s j => f z (b _ (M.transfer w z))
  calc
    _ = (∏ z, a z) * ∏ z, c z := by
      simp only [factors,repr_simple,Finset.prod_mul_distrib]
      rw [Fintype.prod_sigma a,Fintype.prod_sigma c]
      rfl
    _ = _ := by
      rw [← M.pair.prod_comp c,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      simp only [a,c,eval,transfer_eq]

def Contracts (M : Matching s t j) (g : (∀ l, Mixed k V (s (j l)) (t (j l))) →ₘₗ[k] k) :
    Prop :=
  ∀ (x : ∀ z : Port t j, V (label t j z)) (f : ∀ z : Port s j, Dual k (V (label s j z))),
    g (factors s t j x f) = ∏ z, f (M.pair z) (moveVector (M.preserves z) (x z))

theorem unique (b : SetOfBases k d V) (M : Matching s t j)
    (g : (∀ l, Mixed k V (s (j l)) (t (j l))) →ₘₗ[k] k) (h : Contracts M g) :
    g = contractionIn b M := by
  refine Basis.ext_multilinear (fun l => basis b (s (j l)) (t (j l))) fun w => ?_
  let x : ∀ z : Port t j, V (label t j z) := fun z => b _ ((w z.1).1 z.2)
  let f : ∀ z : Port s j, Dual k (V (label s j z)) :=
    fun z => (b _).dualBasis ((w z.1).2 z.2)
  have e : (fun l => basis b (s (j l)) (t (j l)) (w l)) = factors s t j x f :=
    funext fun l => basis_apply b _ _ _
  rw [e,h x f,contractionIn_simple]

variable [∀ i, FiniteDimensional k (V i)]

def contract (k : Type*) [Field k] {I J : Type*} (V : I → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    {r : ℕ} {s t : J → List I} {j : Fin r → J} (M : Matching s t j) :
    (∀ l, Mixed k V (s (j l)) (t (j l))) →ₘₗ[k] k :=
  contractionIn (fun i => Module.finBasis k (V i)) M

theorem contract_simple (M : Matching s t j) : Contracts M (contract k V M) :=
  contractionIn_simple _ M

theorem contract_eq (b : SetOfBases k d V) (M : Matching s t j) :
    contract k V M = contractionIn b M :=
  unique b M _ (contract_simple M)

theorem contract_unique (M : Matching s t j)
    (g : (∀ l, Mixed k V (s (j l)) (t (j l))) →ₘₗ[k] k) :
    Contracts M g ↔ g = contract k V M :=
  ⟨unique (fun i => Module.finBasis k (V i)) M g,fun h => h.symm ▸ contract_simple M⟩

end LeanK6.Divisibility.TensorLattice
end
