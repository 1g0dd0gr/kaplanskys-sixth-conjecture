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

public import LeanK6.InvariantTensors.Contractions.GaugeProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # One factor at a time in a product of general linear groups -/
@[expose] public section
noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField

variable {I J K : Type*} [Field K] (d : I → ℕ)
abbrev Matrices (K : Type*) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) K

def pack (M : Matrices d K) (x : GaugeIndex d) : K :=
  let g := M x.1
  (if x.2.1 then g else g⁻¹) x.2.2.1 x.2.2.2

theorem pack_forward (M : Matrices d K) (i : I) :
    matrixAt d (pack d M) i true = M i := rfl

theorem pack_backward (M : Matrices d K) (i : I) :
    matrixAt d (pack d M) i false = (M i)⁻¹ := rfl

theorem pack_ok {M : Matrices d K} (h : ∀ i, (M i).det ≠ 0) :
    IsGauge d (pack d M) := by
  intro i b
  cases b
  · exact Matrix.nonsing_inv_mul (M i) (isUnit_iff_ne_zero.mpr (h i))
  · exact Matrix.mul_nonsing_inv (M i) (isUnit_iff_ne_zero.mpr (h i))

theorem pack_compose (M N : Matrices d K) :
    compose d (pack d M) (pack d N) = pack d (fun i => M i * N i) := by
  funext ⟨i,b,u,v⟩
  cases b
  · change ((N i)⁻¹ * (M i)⁻¹) u v = (M i * N i)⁻¹ u v
    rw [Matrix.mul_inv_rev]
  · rfl

theorem pack_one : pack d (fun _ => 1) = identity d K := by
  funext ⟨i,b,u,v⟩
  cases b
  · change (1 : Matrix (Fin (d i)) (Fin (d i)) K)⁻¹ u v = (1 : Matrix _ _ K) u v
    rw [inv_one]
  · rfl

theorem of_pack {g : GaugeIndex d → K} (hg : IsGauge d g) :
    (∀ i, (matrixAt d g i true).det ≠ 0) ∧
      pack d (fun i => matrixAt d g i true) = g := by
  refine ⟨fun i => (Matrix.isUnit_det_of_right_inverse (hg i true)).ne_zero,?_⟩
  funext ⟨i,b,u,v⟩
  cases b
  · change (matrixAt d g i true)⁻¹ u v = matrixAt d g i false u v
    rw [Matrix.inv_eq_right_inv (show matrixAt d g i true * matrixAt d g i false = 1 from hg i true)]
  · rfl

variable [DecidableEq I]

def atColor (i : I) (g : Matrix (Fin (d i)) (Fin (d i)) K) : Matrices d K :=
  Function.update (fun _ => 1) i g

@[simp] theorem atColor_here (i : I) (g : Matrix (Fin (d i)) (Fin (d i)) K) :
    atColor d i g i = g := Function.update_self .. 

theorem atColor_away {i j : I} (h : j ≠ i) (g : Matrix (Fin (d i)) (Fin (d i)) K) :
    atColor d i g j = 1 := Function.update_of_ne h .. 

def factorGauge (i : I) (g : Matrix (Fin (d i)) (Fin (d i)) K) := pack d (atColor d i g)

theorem factorGauge_ok (i : I) {g : Matrix (Fin (d i)) (Fin (d i)) K} (hg : g.det ≠ 0) :
    IsGauge d (factorGauge d i g) := by
  apply pack_ok
  intro j
  by_cases h : j = i
  · subst j; simpa
  · rw [atColor_away d h, Matrix.det_one]
    exact one_ne_zero

theorem factorGauge_mul (i : I) (g h : Matrix (Fin (d i)) (Fin (d i)) K) :
    compose d (factorGauge d i g) (factorGauge d i h) = factorGauge d i (g*h) := by
  unfold factorGauge
  rw [pack_compose]
  apply congrArg (pack d)
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp only [atColor_away d hj,Matrix.one_mul]

theorem factorGauge_comm {i j : I} (hij : i ≠ j)
    (g : Matrix (Fin (d i)) (Fin (d i)) K) (h : Matrix (Fin (d j)) (Fin (d j)) K) :
    compose d (factorGauge d i g) (factorGauge d j h) =
      compose d (factorGauge d j h) (factorGauge d i g) := by
  unfold factorGauge
  rw [pack_compose,pack_compose]
  apply congrArg (pack d)
  funext k
  by_cases hk : k = i
  · subst k; rw [atColor_away d hij,Matrix.mul_one,Matrix.one_mul]
  · rw [atColor_away d hk,Matrix.mul_one,Matrix.one_mul]

/-- The factorwise fixed-point condition implies invariance for the full product. -/
theorem fixed_of_factors [Finite I] (s t : J → List I)
    {R : Type*} (F : (Coefficient d s t → K) → R)
    (h : ∀ i (g : Matrix (Fin (d i)) (Fin (d i)) K), g.det ≠ 0 →
      ∀ x, F (transformed d s t x (factorGauge d i g)) = F x)
    (a : Coefficient d s t → K) (g : GaugeIndex d → K) (hg : IsGauge d g) :
    F (transformed d s t a g) = F a := by
  letI := Fintype.ofFinite I
  let M : Matrices d K := fun i => matrixAt d g i true
  obtain ⟨hM,he⟩ := of_pack d hg
  let N (S : Finset I) : Matrices d K := fun i => if i ∈ S then M i else 1
  have hS (S : Finset I) : F (transformed d s t a (pack d (N S))) = F a := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : N ∅ = fun _ => 1 := by funext i; simp [N]
      rw [h0,pack_one,transformed_id]
    | @insert i S hi ih =>
      have hiS : pack d (N (insert i S)) =
          compose d (factorGauge d i (M i)) (pack d (N S)) := by
        rw [factorGauge,pack_compose]
        apply congrArg (pack d)
        funext j
        by_cases hj : j = i
        · subst j; simp [N,hi]
        · simp [N,hj,atColor_away d hj]
      rw [hiS,← transformed_compose,h i (M i) (hM i),ih]
  have huniv : N Finset.univ = M := by funext i; simp [N]
  specialize hS Finset.univ
  rw [huniv,show pack d M = g from he] at hS
  exact hS

end LeanK6.IntegralTensors.Orbit
