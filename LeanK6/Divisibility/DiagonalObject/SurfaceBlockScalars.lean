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

public import LeanK6.Divisibility.DiagonalObject.SurfaceFormScalars
public import LeanK6.Divisibility.TensorProducts.TensorIntertwiners
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section
noncomputable section
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal LeanK6.TensorHomCoordinates
open scoped Matrix Kronecker TensorProduct DirectSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

def pb (K : Type) [Field K] (d : Fin n → ℕ) (i j : Fin n) :
    Basis (Fin (d i) × Fin (d j)) K (pairTerm K d i j) :=
  (Pi.basisFun K _).tensorProduct (Pi.basisFun K _).dualBasis

def pairAction (i j : Fin n) (a c : H) : Module.End K (pairTerm K d i j) :=
  TensorProduct.map (rep b hb i a) (dualAction K H (rep b hb j) c)

include hs in
theorem pairAction_matrix (i j : Fin n) (a c : BlockIx d) :
    LinearMap.toMatrix (pb K d i j) (pb K d i j)
       (pairAction b hb i j (b a) (antipode K (b c))) =
       (Split.scalarUnit K d i).mat a ⊗ₖ ((Split.scalarUnit K d j).mat c)ᵀ := by
  rw [pairAction,pb,TensorProduct.toMatrix_map]
  have r := Plank.realize_mat b hb (Split.scalarUnit K d i) a
  have t := Plank.realize_mat b hb (Split.scalarUnit K d j) c
  change LinearMap.toMatrix (Plank.std K _) (Plank.std K _) _ ⊗ₖ _ = _
  rw [show LinearMap.toMatrix (Plank.std K _) (Plank.std K _) (rep b hb i (b a)) = _ from r]
  congr 1
  change LinearMap.toMatrix _ _ (rep b hb j (antipode K (antipode K (b c)))).dualMap = _
  rw [hs]
  rw [LinearMap.dualMap_def,LinearMap.toMatrix_transpose]
  exact congrArg Matrix.transpose t

variable {i j k : Fin n}
def blockHom (G : pairTerm K d i j →ₗ[K] term K d k) : Prop :=
  ∀ a c, G.comp (pairAction b hb i j a c) = (pairAction b hb k k a c).comp G

abbrev arr (i : Fin n) := (Split.scalarUnit K d i).mat

include hs

theorem block_slices {G : pairTerm K d i j →ₗ[K] term K d k} (hg : blockHom b hb G) :
    let F := LinearMap.toMatrix (pb K d i j) (pb K d k k) G
    (∀ y x, leftSlice F y x ∈ arrows (Split.scalarUnit K d i) (Split.scalarUnit K d k)) ∧
    (∀ w v, (rightSlice F w v)ᵀ ∈ arrows (Split.scalarUnit K d k) (Split.scalarUnit K d j)) := by
  let F := LinearMap.toMatrix (pb K d i j) (pb K d k k) G
  have gen (a c : BlockIx d) : F * (arr (K:=K) (d:=d) i a ⊗ₖ (arr j c)ᵀ) =
      (arr k a ⊗ₖ (arr k c)ᵀ) * F := by
    have e := congrArg (LinearMap.toMatrix (pb K d i j) (pb K d k k)) (hg (b a) (antipode K (b c)))
    rwa [LinearMap.toMatrix_comp _ (pb K d i j),LinearMap.toMatrix_comp _ (pb K d k k),
      pairAction_matrix b hb hs,pairAction_matrix b hb hs] at e
  have ut (l : Fin n) : ∑ a, ((matrixTable d).unitCoeff a : K) • (arr (K:=K) (d:=d) l a)ᵀ = 1 := by
    have e := congrArg Matrix.transpose (Split.scalarUnit K d l).unit
    simpa only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_one,arr] using e
  have e := (intertwines_iff F (arr i) (arr k) (fun c => (arr j c)ᵀ) (fun c => (arr k c)ᵀ)
    (fun a => ((matrixTable d).unitCoeff a : K)) (fun a => ((matrixTable d).unitCoeff a : K))
    (Split.scalarUnit K d i).unit (Split.scalarUnit K d k).unit (ut j) (ut k)).mp gen
  refine ⟨e.1, ?_⟩
  intro w v a
  have q := congrArg Matrix.transpose (e.2 w v a).symm
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using q

variable [∀ i, NeZero (d i)]

theorem block_off {G : pairTerm K d i j →ₗ[K] term K d k} (hg : blockHom b hb G)
    (hne : i ≠ k ∨ j ≠ k) : G = 0 := by
  have hh := block_slices b hb hs hg
  apply (LinearMap.toMatrix (pb K d i j) (pb K d k k)).injective
  rw [map_zero]
  ext ⟨w,y⟩ ⟨v,x⟩
  rcases hne with h | h
  · exact congrFun (congrFun (Split.schur_off h (hh.1 y x)) w) v
  · exact congrFun (congrFun (Split.schur_off h.symm (hh.2 w v)) x) y

theorem block_diag (i : Fin n) {G : term K d i →ₗ[K] term K d i} (hg : blockHom b hb G) :
    ∃ c : K, G = c • LinearMap.id := by
  let F := LinearMap.toMatrix (pb K d i i) (pb K d i i) G
  have hh := block_slices b hb hs hg
  let c := F (0,0) (0,0)
  refine ⟨c, ?_⟩
  apply (LinearMap.toMatrix (pb K d i i) (pb K d i i)).injective
  rw [map_smul,LinearMap.toMatrix_id]
  ext ⟨w,y⟩ ⟨v,x⟩
  have p := congrFun (congrFun (Split.schur (hh.1 y x)) w) v
  have q := congrFun (congrFun (Split.schur (hh.2 0 0)) x) y
  change F (w,y) (v,x) = F (0,y) (0,x) * (1 : Matrix (Fin (d i)) _ K) w v at p
  change F (0,y) (0,x) = c * (1 : Matrix (Fin (d i)) _ K) x y at q
  change F (w,y) (v,x) = c * (1 : Matrix (Fin (d i) × Fin (d i)) _ K) (w,y) (v,x)
  rw [p,q]
  by_cases h : w = v <;> by_cases h' : y = x <;>
    simp [Matrix.one_apply,h,h',Ne.symm,eq_comm]

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
