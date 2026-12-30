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

public import LeanK6.Divisibility.DiagonalObject.Bound
public import LeanK6.Divisibility.DiagonalObject.Legs
public import LeanK6.Algebra.TracePairing
public import LeanK6.Divisibility.DiagonalObject.BetaEigen
public import LeanK6.Divisibility.PrimeValuations.BoundedSpectrum
public import LeanK6.Divisibility.PartialTraces.Resolution

public section

/-! # The exterior action in product coordinates -/

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module Matrix
open LeanK6.Ultra LeanK6.TracePairing LeanK6.LocalBridge LeanK6.PartialTrace
open LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Tag.prod Tag.unit Letter.tensor Letter.empty
  LeanK6.Flag.TensorSlots.State.contra

set_option maxHeartbeats 800000
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {E : Type} [Ring E] [HopfAlgebra (Local p) E]
  {n : ℕ} {d : Fin n → ℕ}
variable {bE : Basis ((BlockIx d) × (BlockIx d)) (Local p) E} {hbE : Fits bE (times (matrixTable d) (matrixTable d))}
  (x : Slot (BlockIx d) → (Local p)) (hx : Valid (matrixTable d) x) (he : read bE = grid x (cop x))

variable
  {V : Type} [Fintype V] (F : BlockIx d → Matrix V V (Local p))
  (P Q : Tag bE hbE) (ep : P.V ≃ V) (eq : Q.V ≃ V)
  (hP : ∀ a c i j, P.act.mat (a,c) i j = counit x c * F a (ep i) (ep j))
  (hQ : ∀ a c i j, Q.act.mat (a,c) i j = counit x a * F c (eq i) (eq j))

include hx he hP hQ in
theorem exterior_action_on (a c : (BlockIx d)) :
    Matrix.reindexAlgEquiv (Local p) (Local p) (ep.prodCongr eq) ((P.prod Q).act.mat (a,c)) =
      F a ⊗ₖ F c := by
  let A : (BlockIx d) → Matrix P.V P.V (Local p) := fun j => (F j).submatrix ep ep
  let B : (BlockIx d) → Matrix Q.V Q.V (Local p) := fun j => (F j).submatrix eq eq
  have h₁ (a c : (BlockIx d)) : P.act.mat (a,c) = counit x c • A a := Matrix.ext (hP a c)
  have h₂ (a c : (BlockIx d)) : Q.act.mat (a,c) = counit x a • B c := Matrix.ext (hQ a c)
  have h := tensorLeg (U:=P.act) (Z:=Q.act) hx (read_valid bE hbE) he A B h₁ h₂ a c
  change Matrix.reindexAlgEquiv (Local p) (Local p) (ep.prodCongr eq)
    ((P.act.tensor (read_valid bE hbE) Q.act).mat (a,c)) = _
  rw [h]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,
    A,B]

end LeanK6.TraceBounds.Stage
