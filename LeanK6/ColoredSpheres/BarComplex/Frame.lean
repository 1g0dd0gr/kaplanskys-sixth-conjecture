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

public import LeanK6.ColoredSpheres.BarComplex.Global
public import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Clearing a local basis in §3.4

A free basis after localization gives a global family of vectors
and functionals whose expansion is a denominator times the identity.
This will give a contraction up to multiplication by that denominator,
without localizing a complex term by term.
-/
noncomputable section
open Module LinearMap TensorProduct
namespace LeanK6.ColoredSpheres.Bar
variable {R D M N ι : Type*} [CommRing R] [CommRing D] [Algebra R D]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module D N] [IsScalarTower R D N] (S : Submonoid R) [IsLocalization S D]
  (j : M →ₗ[R] N) [IsLocalizedModule S j]

theorem localTensor :
    ∃ t : M ⊗[R] M →ₗ[R] N ⊗[D] N, IsLocalizedModule S t ∧
      ∀ x y : M, t (x ⊗ₜ[R] y) = j x ⊗ₜ[D] j y := by
  let h := IsLocalizedModule.isBaseChange S D j
  let e := (h.tensorEquiv N).symm.restrictScalars R
  let f := TensorProduct.AlgebraTensorModule.rTensor R M j
  haveI : IsLocalizedModule S f := IsLocalizedModule.rTensor R S j
  refine ⟨e.toLinearMap.comp f,IsLocalizedModule.of_linearEquiv S f e,?_⟩
  intro x y
  change (h.tensorEquiv N).symm (TensorProduct.AlgebraTensorModule.rTensor R M j (x ⊗ₜ[R] y)) =
    j x ⊗ₜ[D] j y
  apply (h.tensorEquiv N).injective
  rw [LinearEquiv.apply_symm_apply,TensorProduct.AlgebraTensorModule.rTensor_tmul]
  unfold IsBaseChange.tensorEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.lTensor_tmul,h.equiv_symm_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]

variable [IsNoetherianRing R] [Module.Finite R M] [Fintype ι]

include j in
theorem frameOfBasis (e : Basis ι D N) :
    ∃ (s : S) (w : ι → M) (f : ι → M →ₗ[R] R), ∀ x, ∑ i, f i x • w i = (s : R) • x := by
  classical
  haveI := Module.finitePresentation_of_finite R M
  haveI : IsLocalizedModule S (Algebra.linearMap R D) := by infer_instance
  choose u hu using fun i => IsLocalizedModule.surj S j (e i)
  choose g a ha using fun i =>
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap R D)
      (((e.coord i).restrictScalars R).comp j)
  let b := fun i => a i * (u i).2
  let s := ∏ i, b i
  let c := fun i => ∏ l ∈ Finset.univ.erase i, b l
  let f := fun i => ((c i : S) : R) • g i
  let w := fun i => (u i).1
  have h (i : ι) (x : M) :
      j (f i x • w i) = (s:R) • (e.repr (j x) i • e i) := by
    have hv : j (w i) = ((u i).2 : R) • e i := (hu i).symm
    have hf : algebraMap R D (g i x) = (a i : R) • e.repr (j x) i := LinearMap.congr_fun (ha i) x
    have hc : s = c i * b i := (Finset.prod_erase_mul _ b (Finset.mem_univ i)).symm
    rw [map_smul,hv,hc]
    change ((c i:R) * g i x) • (((u i).2 : R) • e i) =
      ((c i:R) * ((a i:R) * ((u i).2:R))) • (e.repr (j x) i • e i)
    rw [mul_smul,mul_smul,mul_smul,← IsScalarTower.algebraMap_smul D (g i x),hf,
      smul_assoc,smul_comm (e.repr (j x) i)]
  let L := ∑ i, (LinearMap.toSpanSingleton R M (w i)).comp (f i)
  have hl (x : M) : L x = ∑ i, f i x • w i := by
    simp only [L,LinearMap.sum_apply,comp_apply,toSpanSingleton_apply]
  have he : j.comp L = j.comp ((s:R) • LinearMap.id) := by
    apply LinearMap.ext
    intro x
    rw [comp_apply,hl,map_sum,comp_apply,LinearMap.smul_apply,id_apply,map_smul]
    simp only [h,← Finset.smul_sum,e.sum_repr]
  obtain ⟨t,ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j _ _ he
  refine ⟨t*s,w,fun i => (t:R) • f i,?_⟩
  intro x
  have he' : (t:R) • L x = (t:R) • (s:R) • x := LinearMap.congr_fun ht x
  rw [hl,Finset.smul_sum] at he'
  change _ = ((t:R) * (s:R)) • x
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul]
  exact he'

end LeanK6.ColoredSpheres.Bar

