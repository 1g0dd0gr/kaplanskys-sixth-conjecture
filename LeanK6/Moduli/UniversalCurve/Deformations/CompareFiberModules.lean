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
public import Mathlib.RingTheory.Flat.Equalizer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open scoped TensorProduct
variable {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]

variable [Algebra R B] {M N : Type u} [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M] [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N]

theorem surjective_of_fields (f : M →ₗ[B] N) [Module.Finite B N]
    (h : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Surjective ((f.restrictScalars R).lTensor K)) : Function.Surjective f := by
  let q := (LinearMap.range f).mkQ.restrictScalars R
  have eq : q.comp (f.restrictScalars R) = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
  have a : Subsingleton (N ⧸ LinearMap.range f) := by
    apply trivial_of_fields (R:=R) (B:=B)
    intro K _ _
    have hg : Function.Surjective q := Submodule.mkQ_surjective _
    have hs := LinearMap.lTensor_surjective K hg
    apply (subsingleton_iff_forall_eq (0 : K ⊗[R] (N ⧸ LinearMap.range f))).mpr
    intro z
    obtain ⟨x,rfl⟩ := hs z
    obtain ⟨y,rfl⟩ := h K x
    rw [← LinearMap.lTensor_comp_apply,eq,LinearMap.lTensor_zero,LinearMap.zero_apply]
  exact fun y => show y ∈ LinearMap.range f from
    (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)

theorem injective_of_fields (f : M →ₗ[B] N) [Module.Flat R N] [Module.Finite B (LinearMap.ker f)]
    (s : Function.Surjective f) (h : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective ((f.restrictScalars R).lTensor K)) : Function.Injective f := by
  let g := (LinearMap.ker f).subtype.restrictScalars R
  have hg : Function.Injective g := Subtype.val_injective
  have he : Function.Exact g (f.restrictScalars R) := f.exact_subtype_ker_map
  have a : Subsingleton (LinearMap.ker f) := by
    apply trivial_of_fields (R:=R) (B:=B)
    intro K _ _
    have i := LinearMap.lTensor_injective_of_exact_of_flat (f.restrictScalars R) s g hg he K
    constructor
    intro x y
    apply i
    apply h K
    rw [← LinearMap.lTensor_comp_apply,← LinearMap.lTensor_comp_apply,
      he.linearMap_comp_eq_zero,LinearMap.lTensor_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  exact (injective_iff_map_eq_zero f).mpr fun x hx =>
    congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : LinearMap.ker f) 0)

end LeanK6.Divisibility.RootRatios.CompareFiber
end
