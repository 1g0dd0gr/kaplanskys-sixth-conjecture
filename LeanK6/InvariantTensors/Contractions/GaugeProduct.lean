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

public import LeanK6.InvariantTensors.Contractions.Action

/-! # Multiplication in the product of general linear groups -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.IntegralTensors.Orbit
open LeanK6.GroundField
variable {I J K : Type*} [Field K] (d : I → ℕ)

def identity (K : Type*) [Field K] (x : GaugeIndex d) : K :=
  (1 : Matrix (Fin (d x.1)) (Fin (d x.1)) K) x.2.2.1 x.2.2.2

def compose (g h : GaugeIndex d → K) (x : GaugeIndex d) : K :=
  let b := x.2.1
  if b then (matrixAt d g x.1 true * matrixAt d h x.1 true) x.2.2.1 x.2.2.2
  else (matrixAt d h x.1 false * matrixAt d g x.1 false) x.2.2.1 x.2.2.2

theorem identity_ok : IsGauge d (identity d K) := by
  intro i b
  change (1 : Matrix (Fin (d i)) (Fin (d i)) K) * 1 = 1
  exact one_mul _

theorem compose_ok {g h : GaugeIndex d → K} (hg : IsGauge d g) (hh : IsGauge d h) :
    IsGauge d (compose d g h) := by
  intro i b
  cases b with
  | false =>
    change (matrixAt d h i false * matrixAt d g i false) *
      (matrixAt d g i true * matrixAt d h i true) = 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (matrixAt d g i false),
      show matrixAt d g i false * matrixAt d g i true = 1 from hg i false,
      Matrix.one_mul]
    exact hh i false
  | true =>
    change (matrixAt d g i true * matrixAt d h i true) *
      (matrixAt d h i false * matrixAt d g i false) = 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (matrixAt d h i true),
      show matrixAt d h i true * matrixAt d h i false = 1 from hh i true,
      Matrix.one_mul]
    exact hg i true

def wordAction (w : List I) (L : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    Matrix (WordIndex d w) (WordIndex d w) K :=
  Matrix.of fun u v => ∏ j, L (w.get j) (u j) (v j)

theorem wordAction_one (w : List I) :
    wordAction (K := K) d w (fun _ => 1) = 1 := by
  ext i j
  simp only [wordAction,Matrix.of_apply,Matrix.one_apply,Finset.prod_boole,
    Finset.mem_univ,forall_const,← funext_iff]

theorem wordAction_mul (w : List I)
    (L M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    wordAction d w (fun i => L i * M i) = wordAction d w L * wordAction d w M := by
  ext i j
  simp only [wordAction,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

variable (s t : J → List I)

def layer (a : Coefficient d s t → K) (j : J) :
    Matrix (WordIndex d (t j)) (WordIndex d (s j)) K := Matrix.of fun u v => a ⟨j,u,v⟩

theorem transformed_layer (a : Coefficient d s t → K) (g : GaugeIndex d → K) (j : J) :
    layer d s t (transformed d s t a g) j =
      wordAction d (t j) (fun i => matrixAt d g i true) * layer d s t a j *
      wordAction d (s j) (fun i => matrixAt d g i false) := by
  ext i k
  simp only [layer,Matrix.of_apply,transformed,wordAction,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem transformed_id (a : Coefficient d s t → K) :
    transformed d s t a (identity d K) = a := by
  funext ⟨j,i,k⟩
  have h := transformed_layer d s t a (identity d K) j
  have he : ∀ x b, matrixAt d (identity d K) x b = 1 := fun _ _ => rfl
  simp only [he,wordAction_one,Matrix.one_mul,Matrix.mul_one] at h
  exact congrArg (fun M => M i k) h

theorem transformed_compose (a : Coefficient d s t → K) (g h : GaugeIndex d → K) :
    transformed d s t (transformed d s t a h) g = transformed d s t a (compose d g h) := by
  funext ⟨j,i,k⟩
  have he : layer d s t (transformed d s t (transformed d s t a h) g) j =
      layer d s t (transformed d s t a (compose d g h)) j := by
    have hf : ∀ x, matrixAt d (compose d g h) x true =
        matrixAt d g x true * matrixAt d h x true := fun _ => rfl
    have hb : ∀ x, matrixAt d (compose d g h) x false =
        matrixAt d h x false * matrixAt d g x false := fun _ => rfl
    simp only [transformed_layer,hf,hb,wordAction_mul,Matrix.mul_assoc]
  exact congrArg (fun M => M i k) he


end LeanK6.IntegralTensors.Orbit
