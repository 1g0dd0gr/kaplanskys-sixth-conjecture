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
public import LeanK6.InvariantTensors.StructureConstants.MarkedFiniteCover
public import LeanK6.InvariantTensors.StructureConstants.ScalarImageDimension

/-!
Restriction of coordinate functions on the marked stabilizer to each translate of its
common scalar subgroup.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

def markedCoordinates (y : D.Entry F → k) : Subalgebra k (D.FixedMarked F y → k) :=
  Algebra.adjoin k (Set.range (fun j : GaugeIndex F.n => fun g : D.FixedMarked F y => g.val j))

def pullMarked {y : D.Entry F → k} (t : D.ScalarWitness k → D.FixedMarked F y) :
    (D.FixedMarked F y → k) →ₐ[k] (D.ScalarWitness k → k) where
  toFun v z := v (t z)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private theorem translate_mem {X : Type} (A : Subalgebra k (X → k))
    (q : X → GaugeIndex F.n → k) (r : GaugeIndex F.n → k)
    (hq : ∀ j, (fun z => q z j) ∈ A) (j : GaugeIndex F.n) :
    (fun z => compose F.n r (q z) j) ∈ A := by
  classical
  rcases j with ⟨l,e,i,j⟩
  cases e with
  | false =>
    let term (u : Fin (F.n l)) : X → k := fun z => q z ⟨l,false,i,u⟩ * r ⟨l,false,u,j⟩
    have ht (u : Fin (F.n l)) : term u ∈ A := A.mul_mem (hq _) (A.algebraMap_mem _)
    have hs : (∑ u, term u) ∈ A := A.sum_mem fun u _ => ht u
    convert hs using 1
    funext z
    simp [compose,matrixAt,Matrix.mul_apply,term,Finset.sum_apply]
  | true =>
    let term (u : Fin (F.n l)) : X → k := fun z => r ⟨l,true,i,u⟩ * q z ⟨l,true,u,j⟩
    have ht (u : Fin (F.n l)) : term u ∈ A := A.mul_mem (A.algebraMap_mem _) (hq _)
    have hs : (∑ u, term u) ∈ A := A.sum_mem fun u _ => ht u
    convert hs using 1
    funext z
    simp [compose,matrixAt,Matrix.mul_apply,term,Finset.sum_apply]

/-- Translation by the marked representative and its inverse gives equality of the two
image algebras. -/
theorem marked_translate_coordinates (y : D.Entry F → k) (r : D.FixedMarked F y)
    (t : D.ScalarWitness k → D.FixedMarked F y)
    (ht : ∀ z, (t z).val = F.scale z.val r.val) :
    (D.markedCoordinates F y).map (D.pullMarked F t) = D.scalarGaugeImage F := by
  let B := D.markedCoordinates F y
  let E := B.map (D.pullMarked F t)
  apply le_antisymm
  · rw [markedCoordinates,← Algebra.adjoin_image]
    apply Algebra.adjoin_le
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    change (fun z => (t z).val j) ∈ D.scalarGaugeImage F
    simp_rw [ht,Rules.scale]
    exact translate_mem F (D.scalarGaugeImage F (k := k)) (fun z : D.ScalarWitness k => F.scalar z.val) r.val
      (fun j => Algebra.subset_adjoin ⟨j,rfl⟩) j
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    have hj (i : GaugeIndex F.n) : (fun z => (t z).val i) ∈ E :=
      ⟨fun g => g.val i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
    have e (z : D.ScalarWitness k) : compose F.n (flip F.n r.val) (t z).val = F.scalar z.val := by
      rw [ht,Rules.scale,remove_rep F _ _ r.property.1]
    have h := translate_mem F E (fun z => (t z).val) (flip F.n r.val) hj j
    change (fun z : D.ScalarWitness k => F.scalar z.val j) ∈ E
    simpa only [e] using h

end LeanK6.Structure.Shape
