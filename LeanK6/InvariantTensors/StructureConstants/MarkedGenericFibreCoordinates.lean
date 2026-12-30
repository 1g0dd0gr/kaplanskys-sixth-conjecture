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
public import LeanK6.InvariantTensors.StructureConstants.MarkedGaugeGenerators
/-!
Translation by the generic gauge identifies the coordinate functions on the geometric
generic fibre with those on the stabilizer. The inverse translation also preserves
coordinate functions.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
open scoped TensorProduct
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

private theorem leftTranslate_mem {X : Type} (A : Subalgebra k (X → k))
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


abbrev overTensorRing (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] := E ⊗[A] G

def actualPureTensor (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] (b : E) (z : G) : overTensorRing A E G := b ⊗ₜ[A] z

theorem actualTensorInduction (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] (C : overTensorRing A E G → Prop)
    (pure : ∀ b z, C (actualPureTensor A E G b z)) (add : ∀ x y, C x → C y → C (x+y))
    (x : overTensorRing A E G) : C x := TensorProduct.inductionOn x pure add

abbrev orbitTensorRing (w : D.Entry F → k) :=
  letI : Algebra (model F.n D.src D.tgt k w) (GaugeOmega F k) := (D.genericOrbitMap F w).toAlgebra
  overTensorRing (model F.n D.src D.tgt k w) (GaugeOmega F k) (Coord F.n k)

abbrev overTensorAlgebra (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] : Algebra E (overTensorRing A E G) := inferInstance

instance orbitTensorAlgebra (w : D.Entry F → k) : Algebra (GaugeOmega F k) (D.orbitTensorRing F w) :=
  letI : Algebra (model F.n D.src D.tgt k w) (GaugeOmega F k) := (D.genericOrbitMap F w).toAlgebra
  overTensorAlgebra _ _ _

def genericTensorEval (w : D.Entry F → k) :
    D.orbitTensorRing F w →ₐ[GaugeOmega F k] (D.FixedMarked F (D.extendedMarked F w) → GaugeOmega F k) :=
  AlgHom.pi fun s => (D.genericTensorPointsStabilizer F w).symm s

theorem genericTensorEval_range (w : D.Entry F → k) :
    (D.genericTensorEval F w).range = D.markedCoordinates F (D.extendedMarked F w) := by
  classical
  let A := model F.n D.src D.tgt k w
  let Ω := GaugeOmega F k
  let G := Coord F.n k
  let g := genericMatrix (k := k) F
  let κ := (genericGaugeMap F).comp (inc F.n k)
  letI : Algebra A Ω := (D.genericOrbitMap F w).toAlgebra
  let U := D.FixedMarked F (D.extendedMarked F w)
  let B := D.markedCoordinates F (D.extendedMarked F w)
  let v := D.genericTensorEval F w
  let p (s : U) := point F.n κ (compose F.n g s.val) (compose_ok F.n (genericMatrix_ok F) s.property.1)
  have he (s : U) (b : Ω) (z : G) : v (actualPureTensor A Ω G b z) s = b * p s z := by rfl
  have hj (j : GaugeIndex F.n) : (fun s : U => p s (entries F.n k j)) =
      fun s => compose F.n g s.val j := by
    funext s
    exact congrFun (point_entries F.n κ _ (compose_ok F.n (genericMatrix_ok F) s.property.1)) j
  have hvar (j : GaugeIndex F.n) : (fun s : U => s.val j) ∈ B := Algebra.subset_adjoin ⟨j,rfl⟩
  have hp (z : G) : (fun s : U => p s z) ∈ B := by
    have hz : z ∈ Algebra.adjoin k (Set.range (entries F.n k)) := by rw [actual_gauge_generators F]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [hj]
      exact leftTranslate_mem F B (fun (s : U) => s.val) g hvar j
    | algebraMap r =>
      have hr : (fun s : U => p s (algebraMap k G r)) = fun _ : U => κ r := by
        funext s
        exact point_inc F.n _ _ _ _
      rw [hr]
      exact B.algebraMap_mem _
    | add x y hx hy ih jh =>
      rw [show (fun s : U => p s (x+y)) = (fun s : U => p s x) + (fun s : U => p s y) from funext fun s => map_add _ _ _]
      exact B.add_mem ih jh
    | mul x y hx hy ih jh =>
      rw [show (fun s : U => p s (x*y)) = (fun s : U => p s x) * (fun s : U => p s y) from funext fun s => map_mul _ _ _]
      exact B.mul_mem ih jh
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    change v t ∈ B
    apply actualTensorInduction A Ω G (fun x => v x ∈ B) _ _ t
    · intro b z
      have hv : v (actualPureTensor A Ω G b z) = (fun _ : U => b) * (fun s => p s z) := funext fun s => he s b z
      rw [hv]
      exact B.mul_mem (B.algebraMap_mem b) (hp z)
    · intro x y hx hy
      rw [map_add]; exact B.add_mem hx hy
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    have hgen (i : GaugeIndex F.n) : (fun s : U => compose F.n g s.val i) ∈ v.range := by
      refine ⟨actualPureTensor A Ω G 1 (entries F.n k i), ?_⟩
      funext s
      change v (actualPureTensor A Ω G 1 (entries F.n k i)) s = _
      rw [he,one_mul]
      exact congrFun (hj i) s
    have h := leftTranslate_mem F v.range (fun (s : U) => compose F.n g s.val)
      (flip F.n g) hgen j
    change (fun s : U => s.val j) ∈ v.range
    simpa only [remove_rep F g _ (genericMatrix_ok F)] using h

end LeanK6.Structure.Shape
