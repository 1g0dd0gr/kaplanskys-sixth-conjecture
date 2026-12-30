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

public import LeanK6.InvariantTensors.Contractions.BaseField
public import LeanK6.InvariantTensors.TensorLattice.Contraction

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

variable [∀ i, FiniteDimensional k (V i)]

def Integral (O : ValuationSubring k) (s t : J → List I)
    (x : ∀ l, Mixed k V (s l) (t l)) : Prop :=
  ∀ (r : ℕ) (j : Fin r → J) (M : Matching s t j), contract k V M (fun i => x (j i)) ∈ O

variable {p : ℕ} [Fact p.Prime] [Algebra (Padic p) k] (ι : k →ₐ[Padic p] PadicAlgCl p)

theorem contract_value (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ l, Mixed k V (s l) (t l)) {r : ℕ} {j : Fin r → J} (M : Matching s t j) :
    ι (contract k V M (fun i => x (j i))) =
      M.value (ι ∘ coordinates b s t x) := by
  rw [contract_eq b M,contractionIn_apply,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_prod]
  rfl

theorem integral_iff_diagrams [Finite I] (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ l, Mixed k V (s l) (t l)) :
    Integral (baseRing ι) s t x ↔ Diagrams d s t p (ι ∘ coordinates b s t x) := by
  rw [diagrams_iff_matchings]
  apply forall_congr' fun r => forall_congr' fun j => forall_congr' fun M => ?_
  change ι (contract k V M (fun i => x (j i))) ∈ integers p ↔ _
  rw [contract_value ι b s t x M,integral_iff,local_iff]

end LeanK6.Divisibility.TensorLattice
end
