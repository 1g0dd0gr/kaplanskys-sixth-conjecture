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

public import LeanK6.SphereIntegrality.Arithmetic.BoundedFrame
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import LeanK6.SphereIntegrality.Arithmetic.Lisse
public import LeanK6.SphereIntegrality.Arithmetic.Universal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary ℓ-adic representations of the profinite completion. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module
variable {Γ V Δ : Type*} [Group Γ] [Group Δ] [TopologicalSpace Δ] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

abbrev Index (V : Type*) [AddCommGroup V] [Module ℂ V] := Fin (finrank ℂ V)
abbrev BoardAt (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Matrix (Index V) (Index V) (PadicAlgCl p)

theorem disconnected (I : Type*) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace (Matrix I I (PadicAlgCl p))ˣ := by
  let f : (Matrix I I (PadicAlgCl p))ˣ → I → I → PadicAlgCl p := fun A i j => A.val i j
  have c : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    Units.continuous_val.matrix_elem i j
  exact ⟨isTotallyDisconnected_of_image c.continuousOn
    (fun x y e => Units.ext (Matrix.ext (fun i j => congrFun (congrFun e i) j)))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

def matrixAt (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    End ℂ V ≃+* BoardAt p V :=
  (LinearMap.toMatrixAlgEquiv (finBasis ℂ V)).toRingEquiv.trans σ.mapMatrix

theorem matrixAt_apply (A : End ℂ V) (i j : Index V) :
    matrixAt σ V A i j = σ ((finBasis ℂ V).repr (A (finBasis ℂ V j)) i) := by
  change σ (LinearMap.toMatrixAlgEquiv (finBasis ℂ V) A i j) = _
  rw [LinearMap.toMatrixAlgEquiv_apply]

theorem lisse_iff (ρ : Δ →* End ℂ V) :
    Lisse σ ρ ↔ Continuous (fun g => matrixAt σ V (ρ g)) := by
  let b := finBasis ℂ V
  constructor
  · intro h
    apply continuous_matrix
    intro i j
    simp only [matrixAt_apply]
    exact h (b j) (b.coord i)
  intro h v ℓ
  have hc : ∀ j, Continuous (fun g => σ (ℓ (ρ g (b j)))) := by
    intro j
    have e : (fun g => σ (ℓ (ρ g (b j)))) =
        (fun g => ∑ i, matrixAt σ V (ρ g) i j * σ (ℓ (b i))) := by
      funext g
      conv => lhs; rw [← b.sum_repr (ρ g (b j))]
      simp only [map_sum,map_smul,smul_eq_mul,map_mul,matrixAt_apply,b]
    rw [e]
    exact continuous_finsetSum _ (fun i _ => (h.matrix_elem i j).mul continuous_const)
  have e : (fun g => σ (ℓ (ρ g v))) =
      (fun g => ∑ j, σ (b.repr v j) * σ (ℓ (ρ g (b j)))) := by
    funext g
    conv => lhs; rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rw [e]
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hc j))

def matrixIn (b : Basis (Index V) ℂ V) :
    End ℂ V ≃+* BoardAt p V :=
  (LinearMap.toMatrixAlgEquiv b).toRingEquiv.trans σ.mapMatrix

theorem matrixIn_apply (b : Basis (Index V) ℂ V) (A : End ℂ V) (i j : Index V) :
    matrixIn σ b A i j = σ (b.repr (A (b j)) i) := by
  change σ (LinearMap.toMatrixAlgEquiv b A i j) = _
  rw [LinearMap.toMatrixAlgEquiv_apply]

theorem lisse_iff_in (b : Basis (Index V) ℂ V) (ρ : Δ →* End ℂ V) :
    Lisse σ ρ ↔ Continuous (fun g => matrixIn σ b (ρ g)) := by
  constructor
  · intro h
    apply continuous_matrix
    intro i j
    simp only [matrixIn_apply]
    exact h (b j) (b.coord i)
  intro h v ℓ
  have hc : ∀ j, Continuous (fun g => σ (ℓ (ρ g (b j)))) := by
    intro j
    have e : (fun g => σ (ℓ (ρ g (b j)))) =
        (fun g => ∑ i, matrixIn σ b (ρ g) i j * σ (ℓ (b i))) := by
      funext g
      conv => lhs; rw [← b.sum_repr (ρ g (b j))]
      simp only [map_sum,map_smul,smul_eq_mul,map_mul,matrixIn_apply]
    rw [e]
    exact continuous_finsetSum _ (fun i _ => (h.matrix_elem i j).mul continuous_const)
  have e : (fun g => σ (ℓ (ρ g v))) =
      (fun g => ∑ j, σ (b.repr v j) * σ (ℓ (ρ g (b j)))) := by
    funext g
    conv => lhs; rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rw [e]
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hc j))

theorem extend_source [Monoid.FG Γ] (τ : Γ →* End ℂ V) (h : IntegralSource σ τ) :
    ∃ ρ : Prof.Completion Γ →* End ℂ V, Lisse σ ρ ∧ ρ.comp (Prof.iota Γ) = τ := by
  obtain ⟨b,r,hu⟩ := h
  let f : Γ →* BoardAt p V := (matrixIn σ b).toMonoidHom.comp τ
  letI : TotallyDisconnectedSpace (BoardAt p V)ˣ := disconnected _ p
  obtain ⟨k,hk,ek⟩ := Prof.extend_closure f.toHomUnits (compact_closure f r hu)
  let ρ := (matrixIn σ b).symm.toMonoidHom.comp ((Units.coeHom _).comp k)
  have e (g) : matrixIn σ b (ρ g) = (k g).val := RingEquiv.apply_symm_apply _ _
  refine ⟨ρ,(lisse_iff_in σ b ρ).mpr ?_,?_⟩
  · simp only [e]
    exact Units.continuous_val.comp hk
  apply MonoidHom.ext
  intro g
  apply (matrixIn σ b).injective
  rw [MonoidHom.comp_apply,e]
  exact congrArg Units.val (DFunLike.congr_fun ek g)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
