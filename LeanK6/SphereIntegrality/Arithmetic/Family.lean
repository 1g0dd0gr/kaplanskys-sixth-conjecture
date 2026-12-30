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

public import LeanK6.SphereIntegrality.Arithmetic.FlatTrace
public import LeanK6.SphereIntegrality.Arithmetic.Reduction
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Coordinate rings for arbitrary families of representations.
Using monoid generators includes inverses without additional open
conditions on matrices, even for non-finitely-presented groups. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Set
variable {I K F X Γ : Type*} [Fintype I] [DecidableEq I] [Field F] [Field K]
  [Algebra F K] [Group Γ] (ρ : X → Γ →* Matrix I I K)

def Contains (A : Subalgebra F (X → K)) : Prop :=
  ∀ g i j, (fun x => ρ x g i j) ∈ A

theorem coordinates (F : Type*) [Field F] [Algebra F K] [Monoid.FG Γ] :
    ∃ A : Subalgebra F (X → K), Algebra.FiniteType F A ∧ Contains ρ A := by
  obtain ⟨s,hs,hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  letI : Finite s := hf
  let φ (p : s × I × I) (x : X) := ρ x p.1.val p.2.1 p.2.2
  let A := Algebra.adjoin F (range φ)
  refine ⟨A,Algebra.FiniteType.adjoin_of_finite (finite_range φ),?_⟩
  intro g
  have hg : g ∈ Submonoid.closure s := by rw [hs]; trivial
  induction hg using Submonoid.closure_induction with
  | mem a h =>
    intro i j
    exact Algebra.subset_adjoin (show (fun x => ρ x a i j) ∈ range φ from ⟨(⟨a,h⟩,i,j),rfl⟩)
  | one =>
    intro i j
    simp only [map_one,Matrix.one_apply]
    by_cases h : i = j
    · simp only [if_pos h]; exact A.one_mem
    · simp only [if_neg h]; exact A.zero_mem
  | mul a b _ _ ha hb =>
    intro i j
    rw [show (fun x => ρ x (a*b) i j) =
      ∑ k, (fun x => ρ x a i k) * (fun x => ρ x b k j) from by
        funext x; simp only [map_mul,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]]
    exact A.sum_mem fun k _ => A.mul_mem (ha i k) (hb k j)

variable {A : Subalgebra F (X → K)} (h : Contains ρ A)

theorem Contains.restrict {C : Subalgebra K (X → K)} (s : Set X) (h : Contains ρ C) :
    Contains (fun x : s => ρ x.val) (restrict C s).range :=
  fun g i j => ⟨⟨_,h g i j⟩,rfl⟩

def evalAt (A : Subalgebra F (X → K)) (x : X) : A →+* K :=
  (Pi.evalRingHom (fun _ : X => K) x).comp A.val.toRingHom

def over : Γ →* Matrix I I A where
  toFun g := Matrix.of fun i j => ⟨_,h g i j⟩
  map_one' := by
    ext i j x
    change ρ x 1 i j = ((1 : Matrix I I A) i j).val x
    rw [map_one,Matrix.one_apply,Matrix.one_apply]
    split <;> rfl
  map_mul' g h' := by
    ext i j x
    change ρ x (g*h') i j = evalAt A x ((_ * _ : Matrix I I A) i j)
    rw [map_mul,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl fun a _ => rfl

include h in
theorem specialize (x : X) (g : Γ) : (over ρ h g).map (evalAt A x) = ρ x g := rfl

include h in
theorem overPower {s : Set Γ} (power : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ ∀ x, ρ x (t ^ m) = 1)
    (t : Γ) (ht : t ∈ s) : ∃ m : ℕ, 0 < m ∧ over ρ h (t ^ m) = 1 := by
  obtain ⟨m,hm,H⟩ := power t ht
  refine ⟨m,hm,?_⟩
  ext i j x
  change ρ x (t ^ m) i j = ((1 : Matrix I I A) i j).val x
  rw [H,Matrix.one_apply,Matrix.one_apply]
  split <;> rfl

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
