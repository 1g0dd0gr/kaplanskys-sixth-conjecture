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

public import LeanK6.ColoredSpheres.RibbonOperators.Positive
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Finite generation from homogeneous relations -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
namespace Tails
open LeanK6.PeriodMaps.InvariantIntegral
variable {A : Type*} [Ring A] [Algebra k A]

variable {ρ : J →ₐ[k] Module.End k A} {δ : A →ₐ[k] A} {W U V : Submodule k A}

def below (W : Submodule k A) (n : ℕ) : Submodule k A :=
  ⨆ i ∈ Finset.range (n+1), W ^ i

theorem below_fg (h : W.FG) (n : ℕ) : (below W n).FG :=
  Submodule.fg_biSup _ _ (fun i _ => h.pow i)

theorem below_le {i n : ℕ} (h : i ≤ n) : W ^ i ≤ below W n := by
  unfold below
  refine le_iSup_of_le i ?_
  exact le_iSup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) le_rfl

theorem span_from_low (G : Generated ρ δ W) {n : ℕ} (h : W ^ n ≤ slice ρ W n)
    (S : Type*) [CommRing S] [Algebra k S] [Algebra S A] [IsScalarTower k S A]
    (hc : ∀ i ≤ n, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x)
    (V : Submodule S A) (hV : below W n ≤ V.restrictScalars k) (m : ℕ) :
    W ^ m ≤ V.restrictScalars k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : n ≤ m
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add]
      have hd : W ^ n * W ^ d ≤ slice ρ W n * W ^ d := mul_left_mono (a := W ^ d) h
      apply hd.trans
      rw [slice,Submodule.iSup_mul]
      refine iSup_le fun j => ?_
      rw [Submodule.iSup_mul]
      refine iSup_le fun hj => ?_
      rw [mul_assoc,← pow_add,Submodule.mul_le]
      intro x hx y hy
      obtain ⟨r,rfl⟩ := hc (n-j) (by omega) x hx
      rw [← Algebra.smul_def]
      exact V.smul_mem r (ih (j+d) (by omega) hy)
    · exact (below_le (by omega : m ≤ n)).trans hV

theorem finite_from_low (G : Generated ρ δ W) {n : ℕ} (h : W ^ n ≤ slice ρ W n)
    (S : Type*) [CommRing S] [Algebra k S] [Algebra S A] [IsScalarTower k S A]
    (hc : ∀ i ≤ n, ∀ x ∈ piece ρ W i, ∃ r : S, algebraMap S A r = x) :
    Module.Finite S A := by
  obtain ⟨s,hs⟩ := below_fg G.fg n
  let V := Submodule.span S (↑s : Set A)
  have hV : below W n ≤ V.restrictScalars k := by
    rw [← hs]
    exact Submodule.span_le.mpr fun _ hx => Submodule.subset_span hx
  have htop := iSup_le (span_from_low G h S hc V hV)
  rw [G.total] at htop
  exact ⟨s,eq_top_iff.mpr fun x _ => htop (Submodule.mem_top (x:=x))⟩

theorem low_subalgebra (R : Type*) [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A]
    (hinj : Function.Injective (algebraMap R A)) (h : W.FG) (n : ℕ) :
    ∃ S : Subalgebra k R, Algebra.FiniteType k S ∧
      ∀ x : R, algebraMap R A x ∈ below W n → x ∈ S := by
  let F := (IsScalarTower.toAlgHom k R A).toLinearMap
  let D := below W n
  let P := D.comap F
  let f : P →ₗ[k] D := F.restrict (fun _ hx => hx)
  haveI : Module.Finite k D := Module.Finite.iff_fg.mpr (below_fg h n)
  haveI : Module.Finite k P := Module.Finite.of_injective f
    (fun _ _ e => Subtype.ext (hinj (congrArg Subtype.val e)))
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite k P)
  let S := Algebra.adjoin k (↑s : Set R)
  have hS : P ≤ S.toSubmodule := by
    rw [← hs]
    exact Submodule.span_le.mpr fun _ hx => Algebra.subset_adjoin hx
  exact ⟨S,S.fg_iff_finiteType.mp ⟨s,rfl⟩,fun _ hx => hS hx⟩

end Tails
end LeanK6.ColoredSpheres.Braid


