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

public import LeanK6.Moduli.Stacks.Properness.Descent
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic.ValuedExtension

variable {K : Type} [Field K] [Algebra ℂ K] {O : ValuationSubring K}

def trans (e : ValuedExtension O) (d : ValuedExtension e.ring) : ValuedExtension O := by
  let := Algebra.compHom d.field (algebraMap K e.field)
  have : IsScalarTower K e.field d.field :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := e.field) (A := d.field) fun _ => rfl
  have : Module.Finite K d.field := Module.Finite.trans e.field d.field
  have : IsScalarTower ℂ K d.field := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ e.field d.field,
      IsScalarTower.algebraMap_apply ℂ K e.field,IsScalarTower.algebraMap_apply K e.field d.field]
  refine { field := d.field, ring := d.ring, restrict := ?_ }
  change d.ring.comap ((algebraMap e.field d.field).comp (algebraMap K e.field)) = O
  rw [← ValuationSubring.comap_comap,d.restrict,e.restrict]

theorem trans_inclusion (e : ValuedExtension O) (d : ValuedExtension e.ring) :
    (e.trans d).inclusion = d.inclusion.comp e.inclusion := rfl

section Closed

variable [IsAlgClosed K] (e : ValuedExtension O)

def back : e.field →ₐ[ℂ] K :=
  (AlgEquiv.ofBijective e.inclusion e.bijective).symm.toAlgHom

theorem back_inclusion : e.back.comp e.inclusion = AlgHom.id ℂ K :=
  AlgHom.ext fun a => (AlgEquiv.ofBijective e.inclusion e.bijective).symm_apply_apply a

theorem inclusion_back : e.inclusion.comp e.back = AlgHom.id ℂ e.field :=
  AlgHom.ext fun a => (AlgEquiv.ofBijective e.inclusion e.bijective).apply_symm_apply a

theorem back_mem (a : e.field) : e.back a ∈ O ↔ a ∈ e.ring := by
  rw [← e.original]
  have he : e.inclusion (e.back a) = a := AlgHom.congr_fun e.inclusion_back a
  rw [he]

variable [Algebra ℂ O] [IsScalarTower ℂ O K]

def backRing : e.ring →ₐ[ℂ] O where
  toRingHom := (e.back.toRingHom.comp (algebraMap e.ring e.field)).codRestrict O
    fun x => (e.back_mem x).mpr x.property
  commutes' := by
    intro c
    apply Subtype.ext
    change e.back (algebraMap e.ring e.field (algebraMap ℂ e.ring c)) =
      algebraMap O K (algebraMap ℂ O c)
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,e.back.commutes]

theorem backRing_comm :
    (IsScalarTower.toAlgHom ℂ O K).comp e.backRing =
      e.back.comp (IsScalarTower.toAlgHom ℂ e.ring e.field) := rfl

end Closed

theorem point (O : ValuationSubring K) [Algebra ℂ O] [IsScalarTower ℂ O K]
    {T : Type} [CommRing T] [Algebra ℂ T] [Nontrivial T]
    (p : K →ₐ[ℂ] T) (hft : p.toRingHom.FiniteType) :
    ∃ (e : ValuedExtension O) (g : T →ₐ[ℂ] e.field), g.comp p = e.inclusion := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field M
  let g := Ideal.Quotient.mkₐ ℂ M
  let i := g.comp p
  have hi : i.toRingHom.FiniteType :=
    (RingHom.FiniteType.of_surjective g.toRingHom (Ideal.Quotient.mkₐ_surjective ℂ M)).comp hft
  let := i.toRingHom.toAlgebra
  have : Module.Finite K (T ⧸ M) := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hi
  have : IsScalarTower ℂ K (T ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  obtain ⟨V,hV⟩ := exists_extension_valuation O (algebraMap K (T ⧸ M))
  let := integralAlgebra V (extended_constants O V hV)
  let := integralTower V (extended_constants O V hV)
  let e : ValuedExtension O := { field := T ⧸ M, ring := V, restrict := hV }
  exact ⟨e,g,rfl⟩

end LeanK6.Divisibility.Algebraic.ValuedExtension
end
