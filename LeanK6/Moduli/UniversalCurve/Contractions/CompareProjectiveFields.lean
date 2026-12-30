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

public import LeanK6.Moduli.UniversalCurve.Deformations.FiberSurjectivity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical
universe u

open scoped TensorProduct
variable {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B]

theorem geometric_to_fields (f : A →ₗ[R] B)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Bijective (f.lTensor K)) (K : Type u) [Field K] [Algebra R K] :
    Function.Bijective (f.lTensor K) := by
  let L := AlgebraicClosure K
  change Function.Bijective (f.baseChange K)
  apply (LinearMap.baseChange_bijective_iff (A:=L) (f:=f.baseChange K)).mp
  rw [LinearMap.baseChange_baseChange]
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L A
  let d := TensorProduct.AlgebraTensorModule.cancelBaseChange R K L L B
  have a : Function.Bijective (f.baseChange L) := h L
  exact d.symm.bijective.comp (a.comp e.bijective)

theorem surjective_of_finite_cokernel (f : A →ₗ[R] B) [Module.Finite R (B ⧸ LinearMap.range f)]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Function.Surjective (f.lTensor K)) :
    Function.Surjective f := by
  let q := (LinearMap.range f).mkQ
  have eq : q.comp f = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  have a : Subsingleton (B ⧸ LinearMap.range f) := by
    apply RootRatios.CompareFiber.trivial_of_fields (R:=R) (B:=R)
    intro K _ _
    have hg : Function.Surjective q := Submodule.mkQ_surjective _
    apply (subsingleton_iff_forall_eq (0 : K ⊗[R] (B ⧸ LinearMap.range f))).mpr
    intro z
    obtain ⟨x,rfl⟩ := LinearMap.lTensor_surjective K hg z
    obtain ⟨y,rfl⟩ := h K x
    rw [← LinearMap.lTensor_comp_apply,eq,LinearMap.lTensor_zero,LinearMap.zero_apply]
  exact fun y => show y ∈ LinearMap.range f from
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
