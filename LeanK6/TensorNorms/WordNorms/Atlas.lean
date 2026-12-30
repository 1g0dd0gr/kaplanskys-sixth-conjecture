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

public import LeanK6.TensorNorms.WordNorms.Central
public import LeanK6.TensorNorms.WordNorms.OrthogonalCuts
public import LeanK6.TensorNorms.Filtrations.UniformProjection
public import LeanK6.TensorNorms.ValuedFields.UltraIntegral
public import LeanK6.Algebra.Double.Generators

@[expose] public section

/-!
# Matrix-unit charts for the center

The simple objects and their comparison maps belong to a single split double.
-/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Block.Realizes

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
    {x : Slot ι → K} {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → K}
    {G : Generators t x (matrixTable d)} (γ : Block.Realizes.{0} G z)

def actF (U : Letter.{0} t x) : Action (matrixTable d) K U.V :=
  (γ.objects U.R U.A U.compatible).choose

theorem actF_R (U : Letter.{0} t x) :
    (G.action (γ.actF U)).mat = U.R.mat :=
  (γ.objects U.R U.A U.compatible).choose_spec.1

theorem actF_A (U : Letter.{0} t x) :
    (G.coaction (γ.actF U)).mat = U.A.mat :=
  (γ.objects U.R U.A U.compatible).choose_spec.2

def simpF (_γ : Block.Realizes.{0} G z) (i : Fin n) : Letter.{0} t x where
  V := Fin (d i)
  R := G.action (Split.scalarUnit K d i)
  A := G.coaction (Split.scalarUnit K d i)
  compatible := G.compatible _

theorem arrows (U V : Letter.{0} t x) :
    Half.arrows (γ.actF U) (γ.actF V) = Maps U V := by
  apply Submodule.ext
  intro f
  rw [show f ∈ _ ↔ _ from γ.maps (γ.actF U) (γ.actF V) f,actF_R,actF_R,actF_A,actF_A]
  rfl

theorem columns (U : Letter.{0} t x) (i : Fin n) :
    Split.Columns (γ.actF U) i = Maps (γ.simpF i) U := by
  apply Submodule.ext
  intro f
  have he := γ.maps (Split.scalarUnit K d i) (γ.actF U) f
  rw [actF_R,actF_A] at he
  exact he

theorem rows (U : Letter.{0} t x) (i : Fin n) :
    Split.Rows (γ.actF U) i = Maps U (γ.simpF i) := by
  apply Submodule.ext
  intro f
  have he := γ.maps (γ.actF U) (Split.scalarUnit K d i) f
  rw [actF_R,actF_A] at he
  exact he

def cp (U : Letter.{0} t x) (i : Fin n) :
    Split.Columns (γ.actF U) i ≃ₗ[K] Maps (γ.simpF i) U :=
  LinearEquiv.ofEq _ _ (γ.columns U i)

def rp (U : Letter.{0} t x) (i : Fin n) :
    Split.Rows (γ.actF U) i ≃ₗ[K] Maps U (γ.simpF i) :=
  LinearEquiv.ofEq _ _ (γ.rows U i)

theorem cp_val (U : Letter.{0} t x) (i : Fin n) (f : Split.Columns (γ.actF U) i) :
    (γ.cp U i f).val = f.val := rfl

theorem rp_val (U : Letter.{0} t x) (i : Fin n) (f : Split.Rows (γ.actF U) i) :
    (γ.rp U i f).val = f.val := rfl

variable [∀ i, NeZero (d i)] [CharZero K]
    (U : Letter.{0} t x) (D : ∀ i, Cut ((γ.actF U).pieces.E i)) (i : Fin n)

def traceEquiv :
    Maps U (γ.simpF i) ≃ₗ[K] Dual K (Maps (γ.simpF i) U) :=
  (γ.rp U i).symm.trans ((Split.traceEquiv (γ.actF U) D i).trans (γ.cp U i).symm.dualMap)

theorem traceEquiv_apply (f : Maps U (γ.simpF i)) (g : Maps (γ.simpF i) U) :
    γ.traceEquiv U D i f g = Matrix.trace (f.val * g.val) :=
  Split.trace_apply (γ.actF U) D i ((γ.rp U i).symm f) ((γ.cp U i).symm g)

end Block.Realizes
end LeanK6.Power.Half.Double
