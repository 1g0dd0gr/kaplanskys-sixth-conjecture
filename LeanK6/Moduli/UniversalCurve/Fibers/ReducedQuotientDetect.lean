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

public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedQuotientRing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

theorem detected_scalar {T : Site} (J : Ideal T.unop) [_root_.IsReduced (T.unop ⧸ J)]
    (z : T.unop) (hz : z ∉ J) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : IsAlgClosed K) (g : spec K ⟶ T),
      g.unop.hom z ≠ 0 ∧ ∀ b ∈ J, g.unop.hom b = 0 := by
  have w : ¬ IsNilpotent (Ideal.Quotient.mk J z) :=
    fun h => hz (Ideal.Quotient.eq_zero_iff_mem.mp h.eq_zero)
  rw [nilpotent_iff_mem_prime] at w
  push Not at w
  obtain ⟨P,hP,h⟩ := w
  let K := AlgebraicClosure P.ResidueField
  let l : T.unop →+* K := (algebraMap P.ResidueField K).comp
    ((algebraMap _ P.ResidueField).comp (Ideal.Quotient.mk J))
  let := (l.comp (algebraMap ℂ T.unop)).toAlgebra
  let g : T.unop →ₐ[ℂ] K := { __ := l, commutes' := fun _ => rfl }
  refine ⟨K,inferInstance,inferInstance,inferInstance,(CommAlgCat.ofHom g).op,?_,?_⟩
  · change l z ≠ 0
    intro e
    apply h
    rw [← Ideal.algebraMap_residueField_eq_zero]
    apply (algebraMap P.ResidueField K).injective
    rw [map_zero]
    exact e
  · intro b hb
    change l b = 0
    rw [show l b = algebraMap P.ResidueField K
      (algebraMap (T.unop ⧸ J) P.ResidueField (Ideal.Quotient.mk J b)) from rfl,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero,map_zero]

theorem closed_detect {T : Site} [IsLocalRing X.unop] (f : T ⟶ X)
    [_root_.IsReduced (T.unop ⧸ (IsLocalRing.maximalIdeal X.unop).map f.unop.hom.toRingHom)]
    (z : T.unop) (hz : z ∉ (IsLocalRing.maximalIdeal X.unop).map f.unop.hom.toRingHom) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : IsAlgClosed K) (g : spec K ⟶ T),
      g.unop.hom z ≠ 0 ∧ ∀ a ∈ IsLocalRing.maximalIdeal X.unop, (g ≫ f).unop.hom a = 0 := by
  obtain ⟨K,b,c,d,g,e,q⟩ := detected_scalar (T:=T) _ z hz
  exact ⟨K,b,c,d,g,e,fun a h => q _ (Ideal.mem_map_of_mem _ h)⟩

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
