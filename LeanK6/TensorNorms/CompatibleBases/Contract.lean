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

public import LeanK6.TensorNorms.CompatibleBases.Values

/-! # Bounded vectors, pairings, and the finite trace gap -/
@[expose] public section
noncomputable section
namespace LeanK6.Tower
open LeanK6.GroundField LeanK6.Ultra LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit
open Module Filter
set_option maxHeartbeats 75000

variable {p : ℕ} [Fact p.Prime]
    {I J D X Y Z : Type} [Fintype I] [Fintype J] [Fintype D]
local notation "k" => PadicAlgCl p
variable [AddCommGroup X] [Module (PadicAlgCl p) X] [AddCommGroup Y] [Module (PadicAlgCl p) Y]
    [AddCommGroup Z] [Module (PadicAlgCl p) Z]
    {A : ℕ → Basis I (PadicAlgCl p) X} {B : ℕ → Basis J (PadicAlgCl p) Y} {C : ℕ → Basis D (PadicAlgCl p) Z}
    {x : ℕ → X} {y : ℕ → Y}

def BVec (A : ℕ → Basis I (PadicAlgCl p) X) (x : ℕ → X) := ∀ i, Bdd fun n => (A n).repr (x n) i

theorem BVec.basic [DecidableEq I] (A : ℕ → Basis I (PadicAlgCl p) X) (i : I) :
    BVec A (fun n => A n i) := by
  intro j
  simp only [Basis.repr_self_apply]
  exact Bdd.const _

theorem BVec.smul {s : ℕ → k} (hs : Bdd s) (hx : BVec A x) :
    BVec A fun n => s n • x n := by
  intro i
  simp only [map_smul,smul_apply,smul_eq_mul]
  exact hs.mul (hx i)

theorem BVec.sum {z : ℕ → D → X} (h : ∀ d, BVec A (fun n => z n d)) :
    BVec A (fun n => ∑ d, z n d) := by
  intro i
  change Bdd fun n => (A n).coord i (∑ d, z n d)
  simp only [map_sum]
  exact Bdd.sum (fun d => h d i)

theorem BVec.linear (F : ℕ → X →ₗ[k] Y)
    (hf : ∀ i, BVec B fun n => F n (A n i)) (hx : BVec A x) :
    BVec B fun n => F n (x n) := by
  have he : (fun n => F n (x n)) =
      fun n => ∑ i, (A n).repr (x n) i • F n (A n i) := by
    funext n
    conv_lhs => rw [← (A n).sum_repr (x n)]
    rw [map_sum]
    simp only [map_smul]
  rw [he]
  exact BVec.sum fun i => BVec.smul (hx i) (hf i)

theorem BVec.binary (F : ℕ → X →ₗ[k] Y →ₗ[k] Z)
    (hf : ∀ i j, BVec C fun n => F n (A n i) (B n j))
    (hx : BVec A x) (hy : BVec B y) : BVec C fun n => F n (x n) (y n) :=
  BVec.linear (fun n => F n (x n))
    (fun j => BVec.linear (fun n => (F n).flip (B n j)) (fun i => hf i j) hx) hy

theorem BVec.test (F : ℕ → X →ₗ[k] k)
    (hf : ∀ i, Bdd fun n => F n (A n i)) (hx : BVec A x) :
    Bdd fun n => F n (x n) := by
  have he : (fun n => F n (x n)) =
      fun n => ∑ i, (A n).repr (x n) i * F n (A n i) := by
    funext n
    conv_lhs => rw [← (A n).sum_repr (x n)]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [he]
  exact Bdd.sum fun i => (hx i).mul (hf i)

theorem BVec.pair (e : Y ≃ₗ[k] Dual k X) (hp : ∀ i j, Bdd fun n => e (B n j) (A n i))
    (hx : BVec A x) (hy : BVec B y) : Bdd fun n => e (y n) (x n) :=
  BVec.test (fun n => e (y n))
    (fun i => BVec.test (fun n => e.toLinearMap.flip (A n i)) (hp i) hy) hx

theorem BVec.of_pair [DecidableEq I] (e : Y ≃ₗ[k] Dual k X)
    (hp : ∀ i j, Bdd fun n => (B n).repr (e.symm ((A n).coord i)) j)
    (hy : ∀ i, Bdd fun n => e (y n) (A n i)) : BVec B y := by
  have he : y = fun n => ∑ i, e (y n) (A n i) • e.symm ((A n).coord i) := by
    funext n
    have hr := congrArg e.symm ((A n).sum_dual_apply_smul_coord (e (y n)))
    rw [map_sum,LinearEquiv.symm_apply_apply] at hr
    simp only [map_smul] at hr
    exact hr.symm
  rw [he]
  exact BVec.sum (fun i => BVec.smul (hy i) (hp i))

theorem BVec.trace_gap [DecidableEq I] (N : ℕ) (hn : N ≠ 0)
    (e : Y ≃ₗ[k] Dual k X)
    (hp : ∀ᶠ n in atTop, ∀ i j, (N : k)^2 * (B n).repr (e.symm ((A n).coord i)) j ∈ integers p)
    (hy : ∀ i, Bdd fun n => e (y n) (A n i)) : BVec B y := by
  apply BVec.of_pair (A := A) e _ hy
  intro i j
  exact Bdd.scaled (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn : (N : k) ≠ 0))
    (hp.mono fun _ hh => hh i j)

end LeanK6.Tower
