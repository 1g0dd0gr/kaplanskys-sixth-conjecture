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

public import LeanK6.InvariantTensors.TensorLattice.Span
public import LeanK6.InvariantTensors.TensorLattice.Scalar
public import LeanK6.InvariantTensors.TensorLattice.Coordinates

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

variable [∀ i, FiniteDimensional k (V i)] {E : Type*} [Field E] [Algebra k E] (O : ValuationSubring E)

theorem lattice_iff_inBasis (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) (B : SetOfBases E d (extended k E V)) :
    (∀ j, extendTuple E s t x j ∈ mixedLattice O (family O B) (s j) (t j)) ↔
      ∀ y, inBasis d s t (algebraMap k E ∘ coordinates b s t x)
        (record (extendedBases E b) B) y ∈ O := by
  rw [member_iff]
  apply forall_congr' fun y => ?_
  rw [change_coordinates (extendedBases E b) B,coordinates_extend]

theorem full_iff_coordinates (b : SetOfBases k d V) (s t : J → List I)
    (x : ∀ j, Mixed k V (s j) (t j)) :
    (∃ B : SetOfBases E d (extended k E V),
      (∀ i, IsFull O (B i)) ∧
      ∀ j, extendTuple E s t x j ∈ mixedLattice O (family O B) (s j) (t j)) ↔
    ∃ B : Standard E d, (∀ i, IsFull O (B i)) ∧
      ∀ y, inBasis d s t (algebraMap k E ∘ coordinates b s t x) B y ∈ O := by
  constructor
  · rintro ⟨B,_,h⟩
    exact ⟨record (extendedBases E b) B, fun i => span_full _ _, (lattice_iff_inBasis O b s t x B).mp h⟩
  rintro ⟨B,_,h⟩
  refine ⟨restore (extendedBases E b) B, fun i => span_full _ _, ?_⟩
  rwa [lattice_iff_inBasis O b s t x,record_restore]

end LeanK6.Divisibility.TensorLattice
end
