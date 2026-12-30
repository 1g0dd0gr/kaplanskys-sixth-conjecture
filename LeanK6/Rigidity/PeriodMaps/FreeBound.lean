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

public import LeanK6.Rigidity.PeriodMaps.Exchange
public import LeanK6.Rigidity.PeriodMaps.Commutant
public import LeanK6.Rigidity.PeriodMaps.WordGrowth
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 6200

/-! §3.2, the free-module bound.  Restriction to tensor words sends
the exchange operators to place permutations.  The row dimension
bounds the image of the permutation algebra for every tensor power.
The commutant estimate then gives the sharp rank bound. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit
open Module LinearMap Submodule
open scoped Classical

variable {k I D B : Type*} [Field k] [Fintype I] [Fintype D]
  [Ring B] [Algebra k B] [Nontrivial B]
  (x : I → D → B)

private def matrixAction (k W : Type*) [Field k] [Fintype W] :
    (W → W → k) →ₗ[k] Module.End k (W → k) where
  toFun q :=
    { toFun := fun f u => ∑ v, q u v * f v
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc]

theorem place_dimension (hx : Exchanges k x)
    (hi : Function.Injective (columns k x)) (m : ℕ) :
    finrank k (placeImage k I m) ≤ (Fintype.card D ^ m) ^ 2 := by
  let U := wordRows k x m
  let Z := (Fin m → D) → U
  let W := Fin m → I
  haveI : Module.Finite k U := Module.Finite.span_of_finite k (Set.finite_range _)
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : B) ≠ 0)
  choose p hp using (word_recovery x hi (n:=m))
  let take (u : W) : Z →ₗ[k] ((Fin m → D) → B) :=
    LinearMap.pi fun a => (proj u).comp (U.subtype.comp (proj a))
  let coeff : Z →ₗ[k] (W → W → k) :=
    LinearMap.pi fun u => LinearMap.pi fun v => π.comp ((p v).comp (take u))
  let L := (matrixAction k W).comp coeff
  have hin : (placeImage k I m).toSubmodule ≤ LinearMap.range L := by
    apply place_span
    intro σ
    let V : Z := fun a => ⟨fun u => word x (u ∘ σ) a, wordRows_perm x hx σ a⟩
    refine ⟨V, ?_⟩
    apply LinearMap.ext
    intro f
    funext u
    change (∑ v, π (p v (word x (u ∘ σ))) * f v) = f (u ∘ σ)
    rw [Finset.sum_eq_single (u ∘ σ)]
    · simp [hp, hπ]
    · intro v _ hv
      rw [hp, ite_eq_right (Ne.symm hv), map_zero, zero_mul]
    · simp
  have hU : finrank k U ≤ Fintype.card D ^ m := by
    simpa only [U, wordRows, Set.finrank, Fintype.card_fun, Fintype.card_fin] using
      (finrank_range_le_card (R:=k) (fun a : Fin m → D =>
        fun w : Fin m → I => word x w a))
  refine (Submodule.finrank_mono hin).trans (L.finrank_range_le.trans ?_)
  change finrank k ((Fin m → D) → U) ≤ _
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, pow_two]
  exact Nat.mul_le_mul_left _ hU

theorem free_module_bound [CharZero k] (hx : Exchanges k x)
    (hi : Function.Injective (columns k x)) : Fintype.card I ≤ Fintype.card D := by
  refine growth_bound (t:=Fintype.card I ^ 2) fun m => ?_
  exact (image_bound k I m).trans (Nat.mul_le_mul (place_dimension x hx hi m) (count_tuples I m))

end LeanK6.ColoredSpheres.Orbit
end
