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

public import LeanK6.Moduli.Stacks.EtaleCharts.Equivalence
public import Mathlib.Algebra.MvPolynomial.Monad

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800


namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

namespace Principal
variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)

abbrev space : Affine where
  I := Option I
  J := Unit
  eqn _ := rename some p * X none - 1

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def read (x : (space p).Pt R) : I → R := x.val ∘ some

theorem mem (a : Option I → R) :
    a ∈ (space p).locus R ↔ aeval (a ∘ some) p * a none = 1 := by
  change (∀ _ : Unit, aeval a (rename some p * X none - 1) = 0) ↔ _
  simp only [map_sub,map_mul,aeval_X,aeval_rename,map_one,sub_eq_zero,forall_const]

theorem relation (x : (space p).Pt R) :
    aeval (read p x) p * x.val none = 1 :=
  (mem p _).mp x.property

theorem unit (x : (space p).Pt R) : IsUnit (aeval (read p x) p) :=
  IsUnit.of_mul_eq_one _ (relation p x)

def ofUnit (a : I → R) (h : IsUnit (aeval a p)) : (space p).Pt R :=
  ⟨fun i => i.elim (↑h.unit⁻¹) a, (mem p _).mpr h.mul_val_inv⟩

theorem read_ofUnit (a : I → R) (h : IsUnit (aeval a p)) :
    read p (ofUnit p a h) = a := rfl

theorem read_injective : Function.Injective (read p (R := R)) := by
  intro x y h
  apply Subtype.ext
  funext i
  rcases i with _|i
  · apply (unit p x).mul_right_inj.mp
    rw [relation,h,relation]
  · exact congrFun h i

def points (R : Type) [CommRing R] [Algebra ℂ R] :
    (space p).Pt R ≃ {a : I → R // IsUnit (aeval a p)} where
  toFun x := ⟨read p x,unit p x⟩
  invFun x := ofUnit p x.val x.property
  left_inv _ := read_injective p rfl
  right_inv _ := by rfl

theorem read_natural (f : R →ₐ[ℂ] S) (x : (space p).Pt R) :
    read p (Affine.push f x) = f ∘ read p x := rfl

theorem read_continuous : Continuous (read p (R := ℂ)) :=
  continuous_pi fun i => (continuous_apply (some i)).comp continuous_subtypeVal

theorem eval_nonzero (x : (space p).C) : aeval (read p x) p ≠ 0 := (unit p x).ne_zero

theorem inverse_eq (x : (space p).C) : x.val none = (aeval (read p x) p)⁻¹ :=
  (unit p x).mul_right_injective ((relation p x).trans (mul_inv_cancel₀ (eval_nonzero p x)).symm)

theorem continuous_of_read {Y : Type*} [TopologicalSpace Y] {f : Y → (space p).C}
    (h : Continuous fun y => read p (f y)) : Continuous f := by
  apply continuous_induced_rng.mpr
  refine continuous_pi ?_
  rintro (_|i)
  · have t : Continuous (fun y => aeval (read p (f y)) p) :=
      (PolynomialData.smooth (d := 1) p).continuous.comp h
    exact (t.inv₀ fun y => eval_nonzero p (f y)).congr fun y => (inverse_eq p (f y)).symm
  · exact (continuous_apply i).comp h

def complexPoints : (space p).C ≃ₜ {a : I → ℂ // aeval a p ≠ 0} where
  toFun x := ⟨read p x,eval_nonzero p x⟩
  invFun a := ofUnit p a.val (isUnit_iff_ne_zero.mpr a.property)
  left_inv _ := read_injective p rfl
  right_inv _ := by rfl
  continuous_toFun := (read_continuous p).subtype_mk _
  continuous_invFun := continuous_of_read p continuous_subtypeVal

end Principal

end LeanK6.Divisibility.RootAlgebra
end
