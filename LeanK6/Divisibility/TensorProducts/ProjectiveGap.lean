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

public import LeanK6.TensorNorms.Filtrations.PairingGap
public import LeanK6.TensorNorms.Filtrations.ProjectiveTensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped TensorProduct
open Module
namespace LeanK6.Orthogonal

variable {K : Type*} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {V U W Y : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
variable {s : V → WithTop ℝ} {t : U → WithTop ℝ} {r : W → WithTop ℝ} {q : Y → WithTop ℝ}

theorem PairingGap.projective_tensor
    [FiniteDimensional K V] [FiniteDimensional K U]
    [FiniteDimensional K W] [FiniteDimensional K Y]
    (hs : IsNorm w s) (ht : IsNorm w t) (hr : IsNorm w r) (hq : IsNorm w q)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (e₁ : W ≃ₗ[K] Dual K V) (e₂ : Y ≃ₗ[K] Dual K U)
    (e : W ⊗[K] Y ≃ₗ[K] Dual K (V ⊗[K] U))
    (he : ∀ y z x u, e (y ⊗ₜ[K] z) (x ⊗ₜ[K] u) = e₁ y x * e₂ z u)
    {γ δ : WithTop ℝ} (g₁ : PairingGap w s r e₁ γ) (g₂ : PairingGap w t q e₂ δ) :
    PairingGap w (projective s t) (projective r q) e (γ + δ) := by
  classical
  obtain ⟨a,ha⟩ := hs.basis B hw
  obtain ⟨b,hb⟩ := ht.basis B hw
  obtain ⟨c,hc⟩ := hr.basis B hw
  obtain ⟨d,hd⟩ := hq.basis B hw
  obtain ⟨ρ,hρ⟩ := hw γ
  obtain ⟨σ,hσ⟩ := hw δ
  rw [← hρ] at g₁
  rw [← hσ] at g₂
  obtain ⟨h₁,k₁⟩ := (ha.pairing_gap_iff hc e₁ ρ).mp g₁
  obtain ⟨h₂,k₂⟩ := (hb.pairing_gap_iff hd e₂ σ).mp g₂
  rw [← hρ,← hσ,← w.map_mul]
  apply ((ha.tensor hb).pairing_gap_iff (hc.tensor hd) e (ρ * σ)).mpr
  constructor
  · rintro ⟨j,l⟩ ⟨i,k⟩
    rw [Basis.tensorProduct_apply',Basis.tensorProduct_apply',he,w.map_mul]
    exact add_nonneg (h₁ j i) (h₂ l k)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    have he' : e.symm ((a.tensorProduct b).dualBasis (i,k)) =
        e₁.symm (a.dualBasis i) ⊗ₜ[K] e₂.symm (b.dualBasis k) := by
      apply e.injective
      rw [e.apply_symm_apply,← dual_coord a b i k]
      apply TensorProduct.ext'
      intro x u
      rw [he,e₁.apply_symm_apply,e₂.apply_symm_apply,TensorProduct.dualDistrib_apply]
    rw [he',Basis.tensorProduct_repr_tmul_apply,smul_eq_mul]
    rw [show ρ * σ * (d.repr (e₂.symm (b.dualBasis k)) l *
        c.repr (e₁.symm (a.dualBasis i)) j) =
        (ρ * c.repr (e₁.symm (a.dualBasis i)) j) *
        (σ * d.repr (e₂.symm (b.dualBasis k)) l) by ring,w.map_mul]
    exact add_nonneg (k₁ i j) (k₂ k l)


end LeanK6.Orthogonal
