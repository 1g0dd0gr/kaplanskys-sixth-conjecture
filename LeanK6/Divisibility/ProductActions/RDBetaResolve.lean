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

public import LeanK6.Divisibility.ProductActions.RDBetaNest

@[expose] public section
noncomputable section
set_option maxRecDepth 6200
set_option maxHeartbeats 600000
namespace LeanK6.TraceBounds.Plank.ResolveBeta
open Module Coalgebra HopfAlgebra LeanK6.GroundField
open LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.Plank.NestedBeta
open scoped TensorProduct

variable {K H U V I J : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable (ρ : H →ₐ[K] End K U) (σ : H →ₐ[K] End K V)

local instance tripleGroup' {W : Type} [AddCommGroup W] [Module K W] : AddCommGroup (Triple K H W) := by
  letI : AddCommGroup (Dual K W ⊗[K] Dual K H) := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup (R := K) (M := Dual K W ⊗[K] Dual K H) (N := W)

/-- For the same middle object, the composition-dual column acts on
the functional and the corresponding row acts on the vector. -/
def tripleCut (c : V →ₗ[K] U) (r : U →ₗ[K] V) : Triple K H U →ₗ[K] Triple K H V :=
  TensorProduct.map (TensorProduct.map c.dualMap LinearMap.id) r

theorem tripleCut_pure (c : V →ₗ[K] U) (r : U →ₗ[K] V)
    (η : Dual K U) (l : Dual K H) (v : U) :
    tripleCut c r (pureTensor η l v) = pureTensor (c.dualMap η) l (r v) := by
  simp only [tripleCut,pureTensor,TensorProduct.map_tmul,LinearMap.id_apply]

theorem dual_cut_comm (c : V →ₗ[K] U)
    (hc : ∀ h, c.comp (σ h) = (ρ h).comp c) (h : H) (η : Dual K U) :
    c.dualMap (dualAction K H ρ h η) = dualAction K H σ h (c.dualMap η) := by
  apply LinearMap.ext
  intro v
  change η (ρ (antipode K h) (c v)) = η (c (σ (antipode K h) v))
  exact congrArg η (LinearMap.congr_fun (hc (antipode K h)) v).symm

theorem tripleCut_fst (c : V →ₗ[K] U) (r : U →ₗ[K] V)
    (hc : ∀ h, c.comp (σ h) = (ρ h).comp c) (h : H) :
    (tripleCut (H:=H) c r).comp (fstAction ρ h) = (fstAction σ h).comp (tripleCut c r) := by
  apply Diagonal.pure_ext
  intro η l v
  simp only [LinearMap.comp_apply,fst_apply,map_sum,tripleCut_pure,dual_cut_comm ρ σ c hc]

theorem tripleCut_snd (c : V →ₗ[K] U) (r : U →ₗ[K] V)
    (hr : ∀ h, r.comp (ρ h) = (σ h).comp r) (h : H) :
    (tripleCut (H:=H) c r).comp (sndAction ρ h) = (sndAction σ h).comp (tripleCut c r) := by
  apply Diagonal.pure_ext
  intro η l v
  have er (a : H) : r (ρ a v) = σ a (r v) := LinearMap.congr_fun (hr a) v
  simp only [LinearMap.comp_apply,snd_apply,map_sum,tripleCut_pure,er]

theorem term_equivariant (c : V →ₗ[K] U) (r : U →ₗ[K] V)
    (hc : ∀ h, c.comp (σ h) = (ρ h).comp c)
    (hr : ∀ h, r.comp (ρ h) = (σ h).comp r) :
    Equivariant (fstAction ρ) (sndAction ρ) ((diagonalMap σ).comp (tripleCut c r)) := by
  constructor
  · intro a x h
    change diagonalMap σ (tripleCut c r (fstAction ρ a x)) h =
      diagonalMap σ (tripleCut c r x) (antipode K a * h)
    rw [show tripleCut c r (fstAction ρ a x) = fstAction σ a (tripleCut c r x) from
      LinearMap.congr_fun (tripleCut_fst ρ σ c r hc a) x]
    exact (diagonalMap_equivariant σ).1 a _ h
  · intro a x h
    change diagonalMap σ (tripleCut c r (sndAction ρ a x)) h =
      diagonalMap σ (tripleCut c r x) (h * a)
    rw [show tripleCut c r (sndAction ρ a x) = sndAction σ a (tripleCut c r x) from
      LinearMap.congr_fun (tripleCut_snd ρ σ c r hr a) x]
    exact (diagonalMap_equivariant σ).2 a _ h

variable [Fintype I] {S : I → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
variable (τ : ∀ i, H →ₐ[K] End K (S i))
variable (c : ∀ i, S i →ₗ[K] U) (r : ∀ i, U →ₗ[K] S i)

def resolve : Triple K H U →ₗ[K] Dual K H :=
  ∑ i, (diagonalMap (τ i)).comp (tripleCut (c i) (r i))

theorem resolve_equivariant (hc : ∀ i h, (c i).comp (τ i h) = (ρ h).comp (c i))
    (hr : ∀ i h, (r i).comp (ρ h) = (τ i h).comp (r i)) :
    Equivariant (fstAction ρ) (sndAction ρ) (resolve τ c r) := by
  constructor
  · intro h x a
    simp only [resolve,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (term_equivariant ρ (τ i) _ _ (hc i) (hr i)).1 h x a
  · intro h x a
    simp only [resolve,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (term_equivariant ρ (τ i) _ _ (hc i) (hr i)).2 h x a

/-- Under β the composition-dual resolution pairs the vectors with the covectors. -/
theorem resolve_close (total : (∑ i, (c i).comp (r i)) = LinearMap.id) :
    close (resolve τ c r) = close (diagonalMap ρ) := by
  apply Diagonal.pure_ext
  intro η l v
  simp only [resolve,close_apply,LinearMap.sum_apply,LinearMap.comp_apply,tripleCut_pure]
  simp only [←kernel_apply,kernel_beta,LinearMap.dualMap_apply,LinearMap.comp_apply,← Finset.mul_sum]
  have e := congrArg η (LinearMap.congr_fun total v)
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply,map_sum] at e
  rw [e]

variable {n : ℕ} {d : Fin n → ℕ} [hd : ∀ i, NeZero (d i)]
variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))
variable [Fintype J] [DecidableEq J]

include b hb hs hd in
theorem resolve_identified (e : Basis J K U)
    (hc : ∀ i h, (c i).comp (τ i h) = (ρ h).comp (c i))
    (hr : ∀ i h, (r i).comp (ρ h) = (τ i h).comp (r i))
    (total : (∑ i, (c i).comp (r i)) = LinearMap.id) :
    diagonalMap ρ = resolve τ c r := by
  exact (SurfaceSummands.beta_detect b hb hs (fstAction ρ) (sndAction ρ)
    ((e.dualBasis.tensorProduct b.dualBasis).tensorProduct e)
    (triple_comm ρ) (resolve_equivariant ρ τ c r hc hr) (diagonalMap_equivariant ρ)
    (resolve_close ρ τ c r total)).symm

end LeanK6.TraceBounds.Plank.ResolveBeta
end
