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

public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.Algebra.Antipode.Eigen
public import LeanK6.Algebra.Antipode.Dual
public import LeanK6.Algebra.Antipode.BetaEndpoint

public section

/-!
# The terminal trace computation (§7.2)

Let x be a split Hopf table over the algebraic closure of the rationals.
Over any field receiving its coefficients, form V with the specified
multiplicities, U = V* ⊗ V, B = H*, and the operator T obtained by
tracing the action on B and then bending both outer legs.
-/

noncomputable section
namespace LeanK6.TraceBounds
open scoped Kronecker
open Matrix LeanK6.GroundField LeanK6.LocalBridge LeanK6.TracePairing

variable {K : Type*} [Field K] {n : ℕ} {d : Fin n → ℕ}
variable {x : Slot (BlockIx d) → AlgebraicClosure ℚ}

/-- A choice of simple basis coordinate in each nonempty block. -/
@[expose] def anchor (hd : ∀ i, NeZero (d i)) (i : Fin n) : SimpleCoord d i :=
  ⟨0, Nat.pos_of_ne_zero (hd i).out⟩

/-- The matrix of T on all multiplicity pairs. -/
@[expose] def multiplicityBlocks (hd : ∀ i, NeZero (d i))
    (m : Fin n → ℕ) (y : Slot (BlockIx d) → K) : PairBlocks (SimpleCoord m) K :=
  fun i j => slice (SimpleCoord d) (bent (TraceBounds.diagonal m y))
    ⟨i, anchor hd i⟩ ⟨j, anchor hd j⟩

/-- The partial trace, once bent, commutes with every simple-coordinate
matrix unit. Involutivity is proved over the algebraic closure of ℚ and
then transported along the given field map. -/
theorem transported_commutes (hd : ∀ i, NeZero (d i)) (hx : Valid (matrixTable d) x)
    (f : AlgebraicClosure ℚ →+* K) (m : Fin n → ℕ) :
    CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m (f ∘ x))) :=
  commutes_of_equivariant
    (Diagonal.commutes_of_table _ (hx.map f) ((AntipodeTrace.involutive_table hd x hx).map f) m)

/-- Evaluation at β and the representing property apply to the same bent operator. -/
theorem trace_identity_via_beta (hd : ∀ i, NeZero (d i)) {y : Slot (BlockIx d) → K}
    (hy : Valid (matrixTable d) y) (hs : Diagonal.InvolutiveTable y) (m : Fin n → ℕ)
    (hT : CommutesWithUnits (D := SimpleCoord d) (M := SimpleCoord m)
      (bent (TraceBounds.diagonal m y))) :
    HasTraceIdentity (((∑ i, d i ^ 2) : ℕ) : K) (fun i => (d i : K))
      (multiplicityBlocks hd m y) := by
  have h : HasTraceIdentity (Fintype.card (BlockIx d) : K)
      (fun i => (Fintype.card (SimpleCoord d i) : K)) (multiplicityBlocks hd m y) := by
    intro f g
    rw [← trace_pair (SimpleCoord d) f g _ _ (slice_independent hT (anchor hd)),
      Diagonal.table_trace_via_beta y hy hs, trace_amplify_mul (SimpleCoord d) f g]
  simpa only [SimpleCoord, Fintype.card_fin, card_blockIx] using h

/-- The trace of the product against f ⊠ g is N times the trace of f g.
In simple coordinates the two sides count two and one simple dimensions,
respectively. -/
theorem transported_trace_identity (hd : ∀ i, NeZero (d i)) (hx : Valid (matrixTable d) x)
    (f : AlgebraicClosure ℚ →+* K) (m : Fin n → ℕ) :
    HasTraceIdentity (((∑ i, d i ^ 2) : ℕ) : K) (fun i => (d i : K))
      (multiplicityBlocks hd m (f ∘ x)) := by
  exact trace_identity_via_beta hd (hx.map f) ((AntipodeTrace.involutive_table hd x hx).map f) m
    (transported_commutes hd hx f m)

end LeanK6.TraceBounds
