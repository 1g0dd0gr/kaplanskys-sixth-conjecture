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

public import LeanK6.InvariantTensors.InfinitesimalRigidity.Tangent
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Algebra.Pi

/-! # Tangents in explicit coordinates on a family of matrices -/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity
variable {k A X ι : Type*} [Field k] [CommRing A] [Algebra k A]

namespace DerivationRules
variable {φ : A →ₐ[k] k} {D : A →ₗ[k] k} (h : DerivationRules φ D)
include h

theorem one : D 1 = 0 := by
  have he := h 1 1
  rw [one_mul,map_one φ,one_mul,mul_one] at he
  exact (add_left_cancel (a := D 1) (by rw [add_zero]; exact he.symm))

theorem scalar (c : k) : D (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h.one,smul_zero]

theorem pow (a : A) (z : k) (hz : D a = z * φ a) (n : ℕ) :
    D (a^n) = (n : k) * z * φ (a^n) := by
  induction n with
  | zero => simp only [pow_zero,h.one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,h,ih,hz,map_mul,Nat.cast_succ]
    ring

theorem prod (s : Finset ι) (x : ι → A) (z : ι → k)
    (hz : ∀ i, D (x i) = z i * φ (x i)) :
    D (∏ i ∈ s, x i) = (∑ i ∈ s, z i) * φ (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,h.one,Finset.sum_empty,zero_mul]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,h,hz,ih,map_mul]
    ring
end DerivationRules

namespace Family
variable (x : ι → X → k)
abbrev ring := Algebra.adjoin k (Set.range x)
def coord (i : ι) : ring x := ⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
def atPoint (y : X) : ring x →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : X => k) y).comp (ring x).val

@[simp] theorem at_coord (y : X) (i : ι) : atPoint x y (coord x i) = x i y := rfl

theorem ext {a b : ring x} (h : ∀ y, atPoint x y a = atPoint x y b) : a = b :=
  Subtype.ext (funext h)

theorem no_tangent (y : X)
    (h : ∀ D : ring x →ₗ[k] k, DerivationRules (atPoint x y) D → ∀ i, D (coord x i) = 0) :
    NoTangent (atPoint x y) := by
  intro D hd
  apply LinearMap.ext
  rintro ⟨f,hf⟩
  change D ⟨f,hf⟩ = 0
  refine Algebra.adjoin_induction (p := fun a ha => D ⟨a,ha⟩ = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i,rfl⟩
    exact h D hd i
  · exact hd.scalar
  · intro u v hu hv a b
    change D ((⟨u,hu⟩ : ring x) + ⟨v,hv⟩) = 0
    rw [map_add,a,b,zero_add]
  · intro u v hu hv a b
    change D ((⟨u,hu⟩ : ring x) * ⟨v,hv⟩) = 0
    rw [hd,a,b,zero_mul,mul_zero,zero_add]

theorem finite [Finite ι] (sep : ∀ y z, (∀ i, x i y = x i z) → y = z)
    (h : ∀ y (D : ring x →ₗ[k] k), DerivationRules (atPoint x y) D → ∀ i, D (coord x i) = 0) :
    Finite X := by
  have hn := Algebra.FiniteType.isNoetherianRing k (ring x)
  exact finite_of_no_tangent (atPoint x)
    (fun y z he => sep y z fun i => DFunLike.congr_fun he (coord x i))
    (fun y => no_tangent x y (h y))

end Family
end LeanK6.Rigidity
