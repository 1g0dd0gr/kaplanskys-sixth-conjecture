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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Pointwise
public import LeanK6.InvariantTensors.InfinitesimalRigidity.Average

/-! # Tensor structures on the identity additive functor

The associator condition is the functor coherence equation in trivalent
bases. Its derivative is a two-cocycle. An explicit partial trace computes
a primitive. Finally the simple scalar gauges remove all remaining
infinitesimal directions.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity.Rules
open Matrix LeanK6.IntegralTensors.Orbit
open scoped Kronecker

variable {S k : Type} [Fintype S] [Field k] [DecidableEq S] (F : Rules S)

def leftAct (g : GaugeIndex F.n → k) (a b c d : S) :=
  action F.n (fun e => (a,b,e)) (fun e => (e,c,d)) (mats F.n g true)

def rightAct (g : GaugeIndex F.n → k) (a b c d : S) :=
  action F.n (fun f => (b,c,f)) (fun f => (a,f,d)) (mats F.n g true)

def TensorStructure (M : F.Associator k) (g : GaugeIndex F.n → k) : Prop :=
  IsGauge F.n g ∧ ∀ a b c d, F.rightAct g a b c d * M.m a b c d =
    M.m a b c d * F.leftAct g a b c d

theorem scale_action (g : GaugeIndex F.n → k) (z : S → kˣ)
    (u v : S → Label S) (r : kˣ) (h : ∀ i, ratio z (u i) * ratio z (v i) = r) :
    action F.n u v (mats F.n (F.scale z g) true) =
      (r : k) • action F.n u v (mats F.n g true) := by
  have hm (l : Label S) : mats F.n (F.scale z g) true l =
      (ratio z l : k) • mats F.n g true l := Matrix.ext fun i j => F.scale_forward z g l i j
  unfold action
  rw [← blockDiagonal'_smul]
  congr 1
  funext i
  rw [hm,hm,smul_kronecker,kronecker_smul,smul_smul,← Units.val_mul,h]
  rfl

theorem tensor_scale (M : F.Associator k)
    (g : GaugeIndex F.n → k) (hg : F.TensorStructure M g) (z : S → kˣ) :
    F.TensorStructure M (F.scale z g) := by
  refine ⟨compose_ok _ hg.1 (F.scalar_ok z),fun a b c d => ?_⟩
  let r : kˣ := z a * z b * z c / z d
  have hl (e : S) : ratio z (a,b,e) * ratio z (e,c,d) = r := by
    simp [ratio,r,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have hr (e : S) : ratio z (b,c,e) * ratio z (a,e,d) = r := by
    simp [ratio,r,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  unfold leftAct rightAct
  rw [F.scale_action g z _ _ r hr,F.scale_action g z _ _ r hl,
    Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg ((r : k) • ·) (hg.2 a b c d)

theorem infinitesimal [CharZero k] (M : F.Associator k)
    (hm : F.LeftInverse M) (ha : F.Averaging M) :
    F.Infinitesimal (F.TensorStructure M) := by
  intro T x hp y D hd
  have hg : ∀ y, IsGauge F.n fun i => x i y := fun y => (hp y).1
  have hx : F.Cocycle M (logarithm F.n x y D) :=
    fun a b c d => logarithmic_identity F.n x hg
      (fun e => (a,b,e)) (fun e => (e,c,d))
      (fun e => (b,c,e)) (fun e => (a,e,d))
      (M.m a b c d) (fun u => (hp u).2 a b c d) y D hd
  obtain ⟨z,hz⟩ := F.coboundary M hm ha _ hx
  refine ⟨z,fun l b i j => ?_⟩
  exact congrArg (fun Q => Q i j) (log_scalar F.n x hg y D hd l _ (hz l) b)

/-- Finiteness of tensor structures on the identity functor up to gauge,
before imposing the unit, braiding and choices of evaluations. -/
theorem tensor_classes [CharZero k] [IsAlgClosed k] (M : F.Associator k)
    (hm : F.LeftInverse M) (ha : F.Averaging M) :
    ∃ (T : Type) (_ : Finite T) (r : T → GaugeIndex F.n → k),
      (∀ i, F.TensorStructure M (r i)) ∧
      ∀ g, F.TensorStructure M g → ∃ i z, g = F.scale z (r i) :=
  F.representatives _ (fun _ h => h.1) (F.tensor_scale M) (F.infinitesimal M hm ha)

end LeanK6.Rigidity.Rules
