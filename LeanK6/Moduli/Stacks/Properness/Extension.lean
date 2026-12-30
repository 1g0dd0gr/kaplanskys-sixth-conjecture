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

public import LeanK6.Moduli.Stacks.Properness.IntegralPoints
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic

structure ValuedExtension {K : Type} [Field K] [Algebra ℂ K] (O : ValuationSubring K) where
  field : Type
  [ops : Field field]
  [algebra : Algebra K field]
  [finite : Module.Finite K field]
  [base : Algebra ℂ field]
  [tower : IsScalarTower ℂ K field]
  ring : ValuationSubring field
  restrict : ring.comap (algebraMap K field) = O
  [coefficients : Algebra ℂ ring]
  [compatible : IsScalarTower ℂ ring field]

attribute [instance] ValuedExtension.ops ValuedExtension.algebra ValuedExtension.finite
  ValuedExtension.base ValuedExtension.tower ValuedExtension.coefficients ValuedExtension.compatible

variable {K : Type} [Field K] [Algebra ℂ K] {O : ValuationSubring K}
    {U R : Affine} {s t : Regular R U}

namespace ValuedExtension

abbrev inclusion (e : ValuedExtension O) := IsScalarTower.toAlgHom ℂ K e.field

theorem original (e : ValuedExtension O) (a : K) : e.inclusion a ∈ e.ring ↔ a ∈ O := by
  change algebraMap K e.field a ∈ e.ring ↔ a ∈ O
  rw [← ValuationSubring.mem_comap,e.restrict]

theorem bijective [IsAlgClosed K] (e : ValuedExtension O) :
    Function.Bijective e.inclusion :=
  IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := e.field)

theorem at_closed_field [IsAlgClosed K] (e : ValuedExtension O) (x : U.Pt K)
    (y : U.Pt e.ring) (r : R.Pt e.field) (hs : s.app r = Affine.push e.inclusion x)
    (ht : t.app r = Affine.generic e.ring y) :
    ∃ a : R.Pt K, s.app a = x ∧ ∀ i, (t.app a).val i ∈ O := by
  obtain ⟨a,rfl⟩ := (Affine.push_image e.bijective.1 r).mpr fun i => e.bijective.2 (r.val i)
  refine ⟨a,Affine.push_injective e.bijective.1 ((s.push_app _ _).trans hs),?_⟩
  have eq := (t.push_app e.inclusion a).trans ht
  have h := (Affine.generic_iff e.ring _).mp ⟨y,eq.symm⟩
  exact fun i => (e.original _).mp (h i)

end ValuedExtension

def ProperByValuations (s t : Regular R U) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] (P : ValuationSubring L)
    [Algebra ℂ P] [IsScalarTower ℂ P L] (x : U.Pt L),
    ∃ e : ValuedExtension P, ∃ y : U.Pt e.ring, ∃ r : R.Pt e.field,
      s.app r = Affine.push e.inclusion x ∧ t.app r = Affine.generic e.ring y

theorem ProperByValuations.valuative (h : ProperByValuations s t) : Valuative s t := by
  intro L _ _ _ P hP x
  let := integralAlgebra P hP
  let := integralTower P hP
  obtain ⟨e,y,r,hs,ht⟩ := h L P x
  exact e.at_closed_field x y r hs ht

end LeanK6.Divisibility.Algebraic
end
