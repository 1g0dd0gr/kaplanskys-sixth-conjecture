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

public import LeanK6.TensorNorms.CompatibleBases.Contract
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! # The limiting lattice basis, in tree coordinates

Both coordinate matrices have bounded entries. Reduction therefore
preserves both inverse equations. Neither matrix needs to be integral.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tower
open LeanK6.GroundField LeanK6.Ultra LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open Matrix Module Filter
set_option maxHeartbeats 160000

section
variable {E X I J : Type} [Field E] [AddCommGroup X] [Module E X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem coordinates_of_inverse (b : Basis I E X) (P : Matrix I J E) (Q : Matrix J I E)
    (hp : P * Q = 1) (hq : Q * P = 1) :
    ∃ c : Basis J E X, (∀ i j, b.repr (c j) i = P i j) ∧
      (∀ j i, c.repr (b i) j = Q j i) := by
  let d := Pi.basisFun E J
  let F := Matrix.toLin d b P
  let G := Matrix.toLin b d Q
  have hf : F.comp G = LinearMap.id := by
    change (Matrix.toLin d b P).comp (Matrix.toLin b d Q) = _
    rw [← Matrix.toLin_mul,hp,Matrix.toLin_one]
  have hg : G.comp F = LinearMap.id := by
    change (Matrix.toLin b d Q).comp (Matrix.toLin d b P) = _
    rw [← Matrix.toLin_mul,hq,Matrix.toLin_one]
  let e : (J → E) ≃ₗ[E] X := LinearEquiv.ofLinearMap F G hf hg
  refine ⟨d.map e,?_,?_⟩
  · intro i j
    have h := congrArg (fun M => M i j) (LinearMap.toMatrix_toLin d b P)
    simpa only [LinearMap.toMatrix_apply,Basis.map_apply] using! h
  · intro j i
    have h := congrArg (fun M => M j i) (LinearMap.toMatrix_toLin b d Q)
    simpa only [LinearMap.toMatrix_apply] using! h

theorem coordinates_sum (b : Basis I E X) (c : Basis J E X) (x : X) (j : J) :
    (∑ i, b.repr x i * c.repr (b i) j) = c.repr x j := by
  have h := congrArg (c.coord j) (b.sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using h

end

variable {p : ℕ} [Fact p.Prime] {X Y I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup X] [Module (PadicAlgCl p) X] [AddCommGroup Y] [Module (Local p) Y]
    (T : ℕ → Basis I (PadicAlgCl p) X) (U : Basis I (Local p) Y)
    (A : ℕ → Basis J (PadicAlgCl p) X) (B : Basis J (Local p) Y)

local notation "k" => PadicAlgCl p
local notation "K" => Local p

def VectorLimit (x : ℕ → X) (y : Y) : Prop :=
  ∀ i, Lim (fun n => (T n).repr (x n) i) (U.repr y i)

structure Lattice : Prop where
  vectors : ∀ j, VectorLimit T U (fun n => A n j) (B j)
  reverse : ∀ i, VectorLimit A B (fun n => T n i) (U i)

theorem lattice_of_bounds (hf : ∀ j, BVec T (fun n => A n j))
    (hg : ∀ i, BVec A (fun n => T n i)) : ∃ B, Lattice T U A B := by
  let C : Matrix I J (bounded k) := Matrix.of fun i j => ⟨_,hf j i⟩
  let D : Matrix J I (bounded k) := Matrix.of fun j i => ⟨_,hg i j⟩
  have hi : ∀ᶠ n in atTop, C.map (atIndex n) * D.map (atIndex n) = 1 ∧
      D.map (atIndex n) * C.map (atIndex n) = 1 := by
    exact Eventually.of_forall fun n => ⟨(T n).toMatrix_mul_toMatrix_flip (A n),
      (A n).toMatrix_mul_toMatrix_flip (T n)⟩
  obtain ⟨h₁,h₂⟩ := change_inverse p C D hi
  obtain ⟨B,hB,hB'⟩ := coordinates_of_inverse U _ _ h₁ h₂
  exact ⟨B,⟨fun j i => ⟨hf j i,(hB i j).symm⟩,fun i j => ⟨hg i j,(hB' j i).symm⟩⟩⟩

variable {T U A B}

theorem Lattice.transfer (h : Lattice T U A B) {x : ℕ → X} {y : Y}
    (hx : VectorLimit T U x y) : VectorLimit A B x y := by
  intro j
  have h' := Lim.sum (z := fun n i => (T n).repr (x n) i * (A n).repr (T n i) j)
    (r := fun i => U.repr y i * B.repr (U i) j) (fun i => (hx i).mul (h.reverse i j))
  exact h'.congr (Eventually.of_forall fun n => coordinates_sum (T n) (A n) (x n) j)
    (coordinates_sum U B y j)

theorem Lim.lift {x : ℕ → k} {a : K} (h : Lim x a)
    (he : ∀ᶠ n in atTop, x n ∈ integers p) : LiftIntegral p a :=
  ⟨x,he,h.choose_spec.symm⟩

end LeanK6.Tower
