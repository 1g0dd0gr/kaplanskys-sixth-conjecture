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

public import LeanK6.Rigidity.SphereComparisons.WordTracks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange

open DiskBraids
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 5300
set_option linter.unusedSectionVars false

variable {k K J J' : Type*} [Field k] [Field K] [Ring J] [Ring J']
  [HopfAlgebra k J] [HopfAlgebra K J']
  {n : ℕ} {d : Fin n → ℕ}
  {σ : k →+* K} {e : J ≃ₐ[k] SplitAlg k d} {e' : J' ≃ₐ[K] SplitAlg K d}
  {T : Crossing k J} {T' : Crossing K J'}
  (D : WordChange σ e e' T T')

local notation "transfer" => wordLift σ e e'

def WordIndex {n : ℕ} (d : Fin n → ℕ) : List (Fin n) → Type
  | [] => Unit
  | i::p => Fin (d i) × WordIndex d p

instance finiteWordIndex (p : List (Fin n)) : Fintype (WordIndex d p) := by
  induction p with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons i p ih =>
    change Fintype (Fin (d i) × WordIndex d p)
    infer_instance

def wordBasis {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) :
    ∀ p : List (Fin n), Basis (WordIndex d p) k (word e p).X
  | [] => Basis.singleton Unit k
  | i::p => (Pi.basisFun k (Fin (d i))).tensorProduct (wordBasis e p)

theorem point_basis (i : Fin n) (a : Fin (d i)) :
    point σ i (Pi.basisFun k _ a) = Pi.basisFun K _ a := by
  funext j
  change σ (Pi.basisFun k _ a j) = Pi.basisFun K _ a j
  simp only [Pi.basisFun_apply,Pi.single_apply]
  split <;> simp

theorem lift_basis (p : List (Fin n)) (a : WordIndex d p) :
    transfer p (wordBasis e p a) = wordBasis e' p a := by
  induction p with
  | nil =>
    change scalar σ (Basis.singleton Unit k a) = Basis.singleton Unit K a
    rw [Basis.singleton_apply,Basis.singleton_apply]
    exact map_one σ
  | cons i p ih =>
    change Fin (d i) × WordIndex d p at a
    rcases a with ⟨a,b⟩
    change transfer (i::p) ((Basis.tensorProduct (Pi.basisFun k _) (wordBasis e p)) (a,b)) =
      (Basis.tensorProduct (Pi.basisFun K _) (wordBasis e' p)) (a,b)
    rw [Basis.tensorProduct_apply,Basis.tensorProduct_apply,transfer_tmul,point_basis,ih]

end LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange
end
