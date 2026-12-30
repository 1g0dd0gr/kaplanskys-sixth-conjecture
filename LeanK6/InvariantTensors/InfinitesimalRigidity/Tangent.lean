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

public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Rigidity via the Zariski tangent space

The normalized set is finite whenever the tangent space vanishes
at each of its points.
Work in its reduced algebra of regular functions. No smoothness assumption
or finite-dimensionality of that algebra is used.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Rigidity

variable {k A X : Type*} [Field k] [CommRing A] [Algebra k A]

def DerivationRules (φ : A →ₐ[k] k) (D : A →ₗ[k] k) : Prop :=
  ∀ r s, D (r * s) = D r * φ s + φ r * D s

def NoTangent (φ : A →ₐ[k] k) : Prop := ∀ D : A →ₗ[k] k, DerivationRules φ D → D = 0

def deviation (φ : A →ₐ[k] k) : A →ₗ[k] A :=
  LinearMap.id - (Algebra.linearMap k A).comp φ.toLinearMap

theorem deviation_apply (φ : A →ₐ[k] k) (a : A) :
    deviation φ a = a - algebraMap k A (φ a) := rfl

theorem deviation_mem (φ : A →ₐ[k] k) (a : A) :
    deviation φ a ∈ RingHom.ker φ.toRingHom := by
  change φ (deviation φ a) = 0
  rw [deviation_apply,map_sub,φ.commutes,show algebraMap k k (φ a) = φ a from rfl,sub_self]

theorem deviation_mul (φ : A →ₐ[k] k) (a b : A) :
    deviation φ (a*b) = deviation φ a * deviation φ b +
      φ b • deviation φ a + φ a • deviation φ b := by
  simp only [deviation_apply,map_mul,Algebra.smul_def]
  ring

theorem square (φ : A →ₐ[k] k) (h : NoTangent φ) :
    let m := RingHom.ker φ.toRingHom
    m ≤ m * m := by
  intro m a ha
  by_contra hn
  have hnot : a ∉ (m * m : Ideal A).restrictScalars k := hn
  obtain ⟨u,hu,hmu⟩ := Submodule.exists_le_ker_of_notMem hnot
  let D := u.comp (deviation φ)
  have hd : DerivationRules φ D := by
    intro x y
    have hz : u (deviation φ x * deviation φ y) = 0 :=
      hmu (Ideal.mul_mem_mul (deviation_mem φ x) (deviation_mem φ y))
    simp only [D,LinearMap.comp_apply,deviation_mul φ x y,map_add,map_smul,hz,
      zero_add,smul_eq_mul,mul_comm (φ y)]
  have he := DFunLike.congr_fun (h D hd) a
  change φ a = 0 at ha
  change u (deviation φ a) = 0 at he
  rw [deviation_apply,ha,map_zero,sub_zero] at he
  exact hu he

variable [IsNoetherianRing A]

theorem isolated (φ : A →ₐ[k] k) (h : NoTangent φ) :
    ∃ r : A, φ r = 1 ∧ ∀ ψ : A →ₐ[k] k, ψ r ≠ 0 → ψ = φ := by
  let m := RingHom.ker φ.toRingHom
  obtain ⟨r,hr,hrm⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m m m.fg_of_isNoetherianRing (square φ h)
  change φ (r - 1) = 0 at hr
  rw [map_sub,map_one,sub_eq_zero] at hr
  refine ⟨r,hr,fun ψ hψ => AlgHom.ext fun a => ?_⟩
  have hz : ψ (r * deviation φ a) = 0 := by
    rw [show r * deviation φ a = 0 from hrm _ (deviation_mem φ a),map_zero]
  rw [map_mul,deviation_apply,map_sub,ψ.commutes,show algebraMap k k (φ a) = φ a from rfl] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hψ)

/-- The separating functions of isolated points generate an ideal.
Noetherianity gives a finite subfamily generating the same ideal. -/
theorem finite_of_no_tangent (p : X → A →ₐ[k] k)
    (hp : Function.Injective p) (h : ∀ x, NoTangent (p x)) : Finite X := by
  classical
  choose r hr hr' using fun x => isolated (p x) (h x)
  obtain ⟨S,hS,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := A) (Set.range r)).mp (Ideal.span (Set.range r)).fg_of_isNoetherianRing
  have hrinj : Function.Injective r := by
    intro x y he
    exact hp (hr' y _ (by rw [← he,hr]; exact one_ne_zero))
  have hsub : Set.range r ⊆ S := by
    rintro _ ⟨x,rfl⟩
    by_contra hn
    have hs : Submodule.span A (S : Set A) ≤ RingHom.ker (p x).toRingHom := by
      apply Submodule.span_le.mpr
      intro a ha
      obtain ⟨y,rfl⟩ := hS ha
      change p x (r y) = 0
      by_contra hne
      exact hn ((hp (hr' y _ hne)).symm ▸ ha)
    have hz : p x (r x) = 0 := hs (hspan ▸ (Submodule.subset_span (Set.mem_range_self x) :
        r x ∈ Submodule.span A (Set.range r)))
    exact one_ne_zero ((hr x).symm.trans hz)
  exact Finite.of_injective (fun x => (⟨r x,hsub (Set.mem_range_self x)⟩ : S))
    (fun _ _ he => hrinj (congrArg Subtype.val he))

end LeanK6.Rigidity
