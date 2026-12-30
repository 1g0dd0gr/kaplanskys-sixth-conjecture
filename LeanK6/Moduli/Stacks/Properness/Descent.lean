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

public import LeanK6.Moduli.Stacks.Properness.Extension
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open Affine

variable {K E : Type} [Field K] [Field E] (O : ValuationSubring K)
    {U R : Affine} {s t : Regular R U}

theorem exists_extension_valuation (f : K →+* E) :
    ∃ V : ValuationSubring E, V.comap f = O := by
  obtain ⟨V,hV,h⟩ := IsLocalRing.exists_factor_valuationRing (f.comp (algebraMap O K))
  refine ⟨V,ValuationSubring.ext _ _ fun x => ⟨?_,fun hx => hV ⟨x,hx⟩⟩⟩
  intro hx
  rcases O.mem_or_inv_mem' x with hxO|hinv
  · exact hxO
  by_cases hx0 : x = 0
  · exact hx0.symm ▸ O.zero_mem
  have hu : IsUnit (⟨x⁻¹,hinv⟩ : O) := by
    apply h.map_nonunit
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
    change f x⁻¹ * f x = 1
    rw [← map_mul,inv_mul_cancel₀ hx0,map_one]
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  have he : x⁻¹ * (a : K) = 1 := congrArg Subtype.val ha
  rw [inv_mul_eq_iff_eq_mul₀ hx0,mul_one] at he
  exact he ▸ a.property

variable [Algebra ℂ K] [Algebra ℂ O] [IsScalarTower ℂ O K]
    [Algebra K E] [Algebra ℂ E] [IsScalarTower ℂ K E]

theorem extended_constants (V : ValuationSubring E) (h : V.comap (algebraMap K E) = O)
    (c : ℂ) : algebraMap ℂ E c ∈ V := by
  rw [IsScalarTower.algebraMap_apply ℂ K E,← ValuationSubring.mem_comap,h]
  exact integral_constants O c

theorem descend_arrow [Algebra.IsIntegral K E] (V : ValuationSubring E)
    (h : V.comap (algebraMap K E) = O) (x : U.Pt K) (r : R.Pt E)
    (hs : s.app r = push (IsScalarTower.toAlgHom ℂ K E) x) (ht : ∀ i, (t.app r).val i ∈ V) :
    ∃ e : ValuedExtension O, ∃ y : U.Pt e.ring, ∃ d : R.Pt e.field,
      s.app d = push e.inclusion x ∧ t.app d = generic e.ring y := by
  let L := IntermediateField.adjoin K (Set.range r.val)
  have : Module.Finite K L := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have : IsScalarTower ℂ L E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ K L,← IsScalarTower.algebraMap_apply K L E,
      IsScalarTower.algebraMap_apply ℂ K E]
  let P := V.comap (algebraMap L E)
  have hP : P.comap (algebraMap K L) = O := by
    refine ValuationSubring.ext _ _ fun a => ?_
    rw [← h]
    change algebraMap L E (algebraMap K L a) ∈ V ↔ algebraMap K E a ∈ V
    rw [← IsScalarTower.algebraMap_apply K L E]
  let := integralAlgebra P (extended_constants O P hP)
  let := integralTower P (extended_constants O P hP)
  let e : ValuedExtension O := {field := L,ring := P,restrict := hP}
  let ψ := IsScalarTower.toAlgHom ℂ L E
  let φ := IsScalarTower.toAlgHom ℂ K L
  obtain ⟨d,hd⟩ := (push_image ψ.injective r).mpr fun i =>
    ⟨⟨r.val i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩,rfl⟩
  have hdO : ∀ i, (t.app d).val i ∈ P := by
    intro i
    rw [← hd,← t.push_app] at ht
    exact ht i
  obtain ⟨y,hy⟩ := (generic_iff P _).mpr hdO
  refine ⟨e,y,d,?_,hy.symm⟩
  change s.app d = push φ x
  apply push_injective ψ.injective
  rw [s.push_app,hd,hs]
  exact Subtype.ext (funext fun i => IsScalarTower.algebraMap_apply K L E _)

theorem Valuative.extension (h : Valuative s t) : ProperByValuations s t := by
  intro L _ _ P _ _ x
  obtain ⟨V,hV⟩ := exists_extension_valuation P (algebraMap L (AlgebraicClosure L))
  obtain ⟨r,hs,ht⟩ := h _ V (extended_constants P V hV)
    (push (IsScalarTower.toAlgHom ℂ L (AlgebraicClosure L)) x)
  exact descend_arrow P V hV x r hs ht

theorem valuative_iff_properByValuations : Valuative s t ↔ ProperByValuations s t :=
  ⟨Valuative.extension, ProperByValuations.valuative⟩

theorem ValuativeDiagonal.extension (h : ValuativeDiagonal s t) :
    UniqueDiagonalExtension s t := by
  intro L _ _ P _ _ x y r hs ht
  let φ := IsScalarTower.toAlgHom ℂ L (AlgebraicClosure L)
  obtain ⟨V,hV⟩ := exists_extension_valuation P (algebraMap L (AlgebraicClosure L))
  have transfer (p : Regular R U) (z : U.Pt P) (hz : p.app r = generic P z) :
      ∀ i, (p.app (push φ r)).val i ∈ V := by
    rw [← p.push_app,hz]
    intro i
    change algebraMap L (AlgebraicClosure L) ((z.val i).val) ∈ V
    rw [← ValuationSubring.mem_comap,hV]
    exact (z.val i).property
  have hr := h _ V (extended_constants P V hV) (push φ r) (transfer _ _ hs) (transfer _ _ ht)
  have hrO (i : R.I) : r.val i ∈ P := by
    rw [← hV]
    exact hr i
  obtain ⟨d,hd⟩ := (generic_iff P r).mpr hrO
  have lift (p : Regular R U) (z : U.Pt P) (hz : p.app r = generic P z) :
      p.app d = z :=
    generic_injective P ((p.generic_app P d).trans ((congrArg p.app hd).trans hz))
  exact ⟨d,⟨lift _ _ hs,lift _ _ ht,hd⟩,fun w hw => generic_injective P (hw.2.2.trans hd.symm)⟩

theorem valuativeDiagonal_iff_extension : ValuativeDiagonal s t ↔ UniqueDiagonalExtension s t :=
  ⟨ValuativeDiagonal.extension, UniqueDiagonalExtension.valuative⟩

end LeanK6.Divisibility.Algebraic
end
