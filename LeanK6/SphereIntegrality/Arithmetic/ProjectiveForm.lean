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

public import LeanK6.SphereIntegrality.Arithmetic.IntegerForm
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Module.Projective

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! An invariant lattice for the full representation in §4.6. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module
open scoped TensorProduct NumberField nonZeroDivisors Classical
set_option maxHeartbeats 590000
set_option maxRecDepth 3900
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
universe u
namespace Common

section
variable {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K]
  [Algebra R F] [IsFractionRing R F] [Algebra F K] [Algebra R K] [IsScalarTower R F K]
  {n : ℕ} (L : Submodule R (Fin n → F))

theorem inverts (a:R⁰) : IsUnit (algebraMap R (Module.End R (Fin n → F)) a.val) := by
  have u := (IsLocalization.map_units F a).map (algebraMap F (Module.End F (Fin n → F)))
  rw [Module.End.isUnit_iff] at u ⊢
  change Function.Bijective (fun x : Fin n → F => a.val • x)
  simp only [← algebraMap_smul F a.val]
  exact u

theorem localize (div : ∀ x : Fin n → F, ∃ a : R, a ≠ 0 ∧ a • x ∈ L) :
    IsBaseChange F L.subtype := by
  apply (isLocalizedModule_iff_isBaseChange R⁰ F _).mp
  refine ⟨fun a => inverts a, ?_, ?_⟩
  · intro x
    obtain ⟨a,z,h⟩ := div x
    exact ⟨(⟨_,h⟩, ⟨a,mem_nonZeroDivisors_of_ne_zero z⟩), rfl⟩
  · intro x y h
    exact ⟨1, by rw [L.subtype_injective h]⟩

theorem vectors (n : ℕ) :
    ∃ e : (K ⊗[F] (Fin n → F)) ≃ₗ[K] (Fin n → K),
      ∀ x : Fin n → F, e (1 ⊗ₜ[F] x) = fun i => algebraMap F K (x i) := by
  let e := ((Pi.basisFun F (Fin n)).baseChange K).equiv (Pi.basisFun K (Fin n)) (Equiv.refl _)
  let f : (Fin n → F) →ₗ[F] (Fin n → K) :=
    LinearMap.pi (fun i => (Algebra.linearMap F K).comp (LinearMap.proj i))
  have h : (e.toLinearMap.restrictScalars F).comp (TensorProduct.mk F K (Fin n → F) 1) = f := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    change e (1 ⊗ₜ[F] Pi.basisFun F (Fin n) i) = _
    rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply]
    ext j
    simp [f, Pi.basisFun_apply, Pi.single_apply, apply_ite]
  exact ⟨e,fun x => DFunLike.congr_fun h x⟩

theorem extend (div : ∀ x : Fin n → F, ∃ a : R, a ≠ 0 ∧ a • x ∈ L) :
    ∃ e : (K ⊗[R] L) ≃ₗ[K] (Fin n → K),
      ∀ x : L, e (1 ⊗ₜ[R] x) = fun i => algebraMap F K (x.val i) := by
  have h := IsBaseChange.comp (localize L div) (TensorProduct.isBaseChange F (Fin n → F) K)
  obtain ⟨e,s⟩ := vectors (K:=K) (F:=F) n
  refine ⟨h.equiv.trans e,fun x => ?_⟩
  rw [LinearEquiv.trans_apply,h.equiv_tmul,one_smul]
  exact s x.val
end

end Common
end LeanK6.PeriodMaps.Sphere.LocalSystems
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open Module
open scoped TensorProduct NumberField nonZeroDivisors Classical
set_option maxHeartbeats 590000
set_option maxRecDepth 3900
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
universe u
namespace Common

variable {Γ:Type*} [Group Γ] {V:Type u} [AddCommGroup V] [Module ℂ V]

/-- One number ring and one projective module suffice for all elements of the group. -/
def ProjectiveForm (τ : Γ →* Module.End ℂ V) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (ι : F →+* ℂ),
    letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (𝓞 F) M) (_ : Module.Finite (𝓞 F) M)
      (_ : Module.Projective (𝓞 F) M) (σ : Γ →* Module.End (𝓞 F) M)
      (e : (ℂ ⊗[𝓞 F] M) ≃ₗ[ℂ] V),
      ∀ g x, τ g (e (1 ⊗ₜ[𝓞 F] x)) = e (1 ⊗ₜ[𝓞 F] σ g x)

theorem ProjectiveForm.integer {τ : Γ →* Module.End ℂ V} (h:ProjectiveForm τ) :
    IntegerForm τ := by
  obtain ⟨F,f,n,ι,h⟩ := h
  letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
  obtain ⟨M,a,m,t,_,σ,e,c⟩ := h
  exact ⟨F,f,n,ι,M,a,m,t,σ,e,c⟩

variable {F:Type} [Field F] [NumberField F] {n:ℕ}
  (B:Γ→*Matrix (Fin n) (Fin n) F) (L:Submodule (𝓞 F) (Fin n→F))
  (act:∀g x,x∈L→(B g).mulVec x∈L)

def action : Γ→*Module.End (𝓞 F) L where
  toFun g :=
    { toFun x := ⟨(B g).mulVec x.val, act g _ x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact Matrix.mulVec_add (B g) x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact Matrix.mulVec_smul (B g) c x.val }
  map_one' := by
    ext x i
    change (B 1).mulVec x.val i = x.val i
    rw [map_one, Matrix.one_mulVec]
  map_mul' := by
    intro g h
    ext x i
    change (B (g*h)).mulVec x.val i = (B g).mulVec ((B h).mulVec x.val) i
    rw [map_mul,Matrix.mulVec_mulVec]

include act in
theorem of_model (ι:F→+*ℂ) (τ:Γ→*Module.End ℂ V) (e:(Fin n→ℂ)≃ₗ[ℂ]V)
    (conj:∀g x,τ g (e x)=e ((B g).map ι |>.mulVec x))
    (fin:Module.Finite (𝓞 F) L) (prj:Module.Projective (𝓞 F) L)
    (div:∀ x:Fin n→F,∃ a:𝓞 F,a≠0∧a•x∈L) :
    ProjectiveForm τ := by
  letI : Algebra F ℂ := ι.toAlgebra
  letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
  letI : IsScalarTower (𝓞 F) F ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v,d⟩ := extend (K:=ℂ) L div
  refine ⟨F,inferInstance,inferInstance,ι,L,inferInstance,inferInstance,fin,prj,action B L act,v.trans e,?_⟩
  intro g x
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,d,d,conj]
  congr 1
  funext i
  exact (ι.map_mulVec (B g) x.val i).symm

end Common
end LeanK6.PeriodMaps.Sphere.LocalSystems
end
