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

public import LeanK6.Divisibility.DiagonalObject.SurfaceTensor

@[expose] public section
noncomputable section
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open scoped Matrix TensorProduct DirectSum

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

abbrev pairTerm (K : Type) [Field K] (d : Fin n → ℕ) (i j : Fin n) :=
  J K d i ⊗[K] Dual K (J K d j)

def actL (i j : Fin n) : H →ₐ[K] Module.End K (pairTerm K d i j) :=
  (Module.End.rTensorAlgHom K _ _).comp (rep b hb i)

def actR (i j : Fin n) : H →ₐ[K] Module.End K (pairTerm K d i j) :=
  (Module.End.lTensorAlgHom K _ _).comp (dualAction K H (rep b hb j))

def formMap {i j : Fin n} (f : Dual K (pairTerm K d i j)) : J K d i →ₗ[K] J K d j :=
  (Module.evalEquiv K (J K d j)).symm.toLinearMap.comp (TensorProduct.curry f)

theorem formMap_pair {i j : Fin n} (f : Dual K (pairTerm K d i j)) (v : J K d i)
    (η : Dual K (J K d j)) : η (formMap f v) = f (v ⊗ₜ[K] η) := by
  change η ((Module.evalEquiv K _).symm (TensorProduct.curry f v)) = _
  rw [Module.apply_evalEquiv_symm_apply,TensorProduct.curry_apply]

include hs

theorem pair_invariant_iff {i j : Fin n} (f : Dual K (pairTerm K d i j)) :
    Invariant (actL b hb i j) (actR b hb i j) f ↔
    ∀ h, (formMap f).comp (rep b hb i h) = (rep b hb j h).comp (formMap f) := by
  rw [invariant_iff]
  constructor
  · intro hf h
    apply LinearMap.ext
    intro v
    apply (Module.evalEquiv K _).injective
    apply LinearMap.ext
    intro η
    change η (formMap f (rep b hb i h v)) = η (rep b hb j h (formMap f v))
    have e := hf h (v ⊗ₜ[K] η)
    change f (((rep b hb i h).rTensor _) (v ⊗ₜ[K] η)) =
      f (((dualAction K H (rep b hb j) (antipode K h)).lTensor _) (v ⊗ₜ[K] η)) at e
    rw [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,← formMap_pair,← formMap_pair] at e
    change _ = η (rep b hb j (antipode K (antipode K h)) (formMap f v)) at e
    rwa [hs] at e
  · intro hF h
    have e : f.comp (actL b hb i j h) = f.comp (actR b hb i j (antipode K h)) := by
      apply TensorProduct.ext'
      intro v η
      change f (((rep b hb i h).rTensor _) (v ⊗ₜ[K] η)) =
        f (((dualAction K H (rep b hb j) (antipode K h)).lTensor _) (v ⊗ₜ[K] η))
      rw [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,← formMap_pair,← formMap_pair]
      change η (formMap f (rep b hb i h v)) = η (rep b hb j (antipode K (antipode K h)) (formMap f v))
      rw [hs]
      exact congrArg η (LinearMap.congr_fun (hF h) v)
    exact LinearMap.congr_fun e

theorem form_arrows {i j : Fin n} {f : Dual K (pairTerm K d i j)}
    (hf : Invariant (actL b hb i j) (actR b hb i j) f) :
    LinearMap.toMatrix' (formMap f) ∈ arrows (Split.scalarUnit K d i) (Split.scalarUnit K d j) := by
  intro a
  have e := congrArg LinearMap.toMatrix' ((pair_invariant_iff b hb hs f).mp hf (b a))
  simp only [LinearMap.toMatrix'_comp] at e
  have em (k : Fin n) : LinearMap.toMatrix' (rep b hb k (b a)) = (Split.scalarUnit K d k).mat a := by
    have m := Plank.realize_mat b hb (Split.scalarUnit K d k) a
    rwa [Plank.std,LinearMap.toMatrix_eq_toMatrix'] at m
  rwa [em,em] at e

variable [∀ i, NeZero (d i)]

theorem form_off {i j : Fin n} (hij : i ≠ j) {f : Dual K (pairTerm K d i j)}
    (hf : Invariant (actL b hb i j) (actR b hb i j) f) : f = 0 := by
  have e := Split.schur_off hij (form_arrows b hb hs hf)
  apply TensorProduct.ext'
  intro v η
  rw [← formMap_pair]
  have e' := congrArg (fun M => M *ᵥ v) e
  simp only [LinearMap.toMatrix'_mulVec,Matrix.zero_mulVec] at e'
  rw [e',map_zero]; rfl

theorem form_diag (i : Fin n) {f : Dual K (term K d i)}
    (hf : Invariant (actL b hb i i) (actR b hb i i) f) :
    ∃ c : K, f = c • contractRight K (J K d i) := by
  have e := Split.schur (form_arrows b hb hs hf)
  refine ⟨LinearMap.toMatrix' (formMap f) 0 0, ?_⟩
  apply TensorProduct.ext'
  intro v η
  rw [← formMap_pair]
  have e' := congrArg (fun M => M *ᵥ v) e
  simp only [LinearMap.toMatrix'_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at e'
  rw [e',map_smul]
  rfl

omit [∀ i, NeZero (d i)] in
theorem evaluation_invariant (i : Fin n) :
    Invariant (actL b hb i i) (actR b hb i i) (contractRight K (J K d i)) := by
  apply (pair_invariant_iff b hb hs _).mpr
  have he : formMap (contractRight K (J K d i)) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply (Module.evalEquiv K _).injective
    apply LinearMap.ext
    intro η
    exact formMap_pair (contractRight K (J K d i)) v η
  rw [he]
  intro h
  rfl

omit hs

theorem evaluation_nonzero (i : Fin n) : contractRight K (J K d i) ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h ((Pi.single (0 : Fin (d i)) (1:K)) ⊗ₜ[K]
    ((Pi.basisFun K (Fin (d i))).coord 0))
  change ((Pi.basisFun K (Fin (d i))).coord 0) (Pi.single 0 (1:K)) = 0 at e
  simpa using e

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
