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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Fixed algebra and orbit polynomial of a finite action by
complex algebra automorphisms. -/
noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical Polynomial BigOperators
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 120000

variable {A G : Type} [CommRing A] [Algebra ℂ A] [Group G]

def fixed (σ : G →* (A ≃ₐ[ℂ] A)) : Subalgebra ℂ A where
  carrier := {a | ∀ g, σ g a = a}
  mul_mem' hx hy := fun g => by rw [map_mul,hx g,hy g]
  add_mem' hx hy := fun g => by rw [map_add,hx g,hy g]
  zero_mem' := fun g => map_zero (σ g)
  one_mem' := fun g => map_one (σ g)
  algebraMap_mem' c := fun g => (σ g).commutes c

@[simp] theorem mem_fixed (σ : G →* (A ≃ₐ[ℂ] A)) {a : A} :
    a ∈ fixed σ ↔ ∀g, σ g a=a := Iff.rfl

variable [Fintype G] (σ : G →* (A ≃ₐ[ℂ] A))

def orbitRaw (a : A) : A[X] := ∏ g : G, (X-C (σ g a))

theorem orbitRaw_map (a : A) (h : G) :
    (orbitRaw σ a).map (σ h).toRingHom = orbitRaw σ a := by
  simp only [orbitRaw,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  change (∏ g : G, (X-C (σ h (σ g a)))) = (∏ g : G, (X-C (σ g a)))
  have step (g : G) : σ h (σ g a) = σ (h*g) a := by
    rw [map_mul]
    rfl
  simp only [step]
  exact Equiv.prod_comp (Equiv.mulLeft h) (fun g : G => X-C (σ g a))

theorem orbitRaw_coeff (a : A) (i : ℕ) : (orbitRaw σ a).coeff i ∈ fixed σ := by
  intro h
  have e := congrArg (fun p : A[X] => p.coeff i) (orbitRaw_map σ a h)
  simpa only [Polynomial.coeff_map] using! e

theorem orbit_lifts (a : A) :
    ∃ p : (fixed σ)[X], p.map (fixed σ).val.toRingHom = orbitRaw σ a := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro i
  exact ⟨⟨(orbitRaw σ a).coeff i,orbitRaw_coeff σ a i⟩,rfl⟩

def orbitPoly (a : A) : (fixed σ)[X] := (orbit_lifts σ a).choose

theorem orbitPoly_map (a : A) :
    (orbitPoly σ a).map (fixed σ).val.toRingHom = ∏ g : G, (X-C (σ g a)) :=
  (orbit_lifts σ a).choose_spec

theorem orbitPoly_monic (a : A) : (orbitPoly σ a).Monic := by
  apply Polynomial.monic_of_injective (show Function.Injective (fixed σ).val.toRingHom from Subtype.val_injective)
  rw [orbitPoly_map]
  exact Polynomial.monic_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)

theorem orbitPoly_root (a : A) : aeval a (orbitPoly σ a) = 0 := by
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  change ((orbitPoly σ a).map (fixed σ).val.toRingHom).eval a = 0
  rw [orbitPoly_map,←Polynomial.coe_evalRingHom,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1:G))
  simp only [Polynomial.coe_evalRingHom,eval_sub,eval_X,eval_C,map_one,AlgEquiv.one_apply,sub_self]

theorem isIntegral_fixed : Algebra.IsIntegral (fixed σ) A :=
  ⟨fun a => ⟨orbitPoly σ a,orbitPoly_monic σ a,orbitPoly_root σ a⟩⟩

end LeanK6.SphereDescent
end

/-! Fibers of restriction to the fixed algebra are precisely the
finite orbits of complex points. -/
noncomputable section
namespace LeanK6.SphereDescent
open Set Polynomial Topology
open scoped Classical BigOperators
set_option maxHeartbeats 1170000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

abbrev Character (A : Type) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ

variable {A G : Type} [CommRing A] [Algebra ℂ A] [Group G]
  (σ : G →* (A ≃ₐ[ℂ] A))

def restrict (u : Character A) : Character (fixed σ) := u.comp (fixed σ).val

def translate (u : Character A) (g : G) : Character A := u.comp (σ g).toAlgHom

@[simp] theorem restrict_translate (u : Character A) (g : G) :
    restrict σ (translate σ u g)=restrict σ u :=
  AlgHom.ext (fun a => congrArg u (a.property g))

theorem translate_one (u : Character A) : translate σ u 1=u := by
  ext a
  simp [translate]

theorem translate_mul (u : Character A) (g h : G) :
    translate σ u (g*h)=translate σ (translate σ u g) h := by
  ext a
  simp [translate,map_mul]

variable [Fintype G]

theorem restrict_surjective : Function.Surjective (restrict σ) := by
  intro c
  let B := fixed σ
  let p : Ideal B := RingHom.ker c.toRingHom
  have cs : Function.Surjective c := fun z => ⟨algebraMap ℂ B z,c.commutes z⟩
  letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective c.toRingHom cs
  letI : Algebra.IsIntegral B A := isIntegral_fixed σ
  have hp : (⊥ : Ideal A).comap (algebraMap B A) ≤ p := by
    have eq : RingHom.ker (algebraMap B A) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective
    change RingHom.ker (algebraMap B A) ≤ p
    rw [eq]
    exact bot_le
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=A) p hp
  letI : q.IsMaximal := hq
  letI : q.LiesOver p := ⟨hqp.symm⟩
  letI : Field (A ⧸ q) := Ideal.Quotient.field q
  let v : (B ⧸ p) ≃ₐ[ℂ] ℂ := Ideal.quotientKerAlgEquivOfSurjective cs
  have hv : Function.Surjective (algebraMap ℂ (B ⧸ p)) :=
    fun y => ⟨v y,(v.symm.commutes (v y)).symm.trans (v.symm_apply_apply y)⟩
  letI : Algebra.IsIntegral ℂ (B ⧸ p) := Algebra.isIntegral_of_surjective hv
  letI : Algebra.IsIntegral ℂ (A ⧸ q) := Algebra.IsIntegral.trans (B ⧸ p)
  let e : ℂ ≃ₐ[ℂ] (A ⧸ q) := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ q),AlgHom.ext (fun b => ?_)⟩
  have hm : b - algebraMap ℂ B (c b) ∈ p := by
    change c (b - algebraMap ℂ B (c b))=0
    rw [map_sub,c.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hq : algebraMap B A (b - algebraMap ℂ B (c b)) ∈ q := by
    change b - _ ∈ Ideal.under B q
    rw [hqp]
    exact hm
  have hd : (Ideal.Quotient.mk q) b.val = algebraMap ℂ (A ⧸ q) (c b) := by
    apply sub_eq_zero.mp
    have er := Ideal.Quotient.eq_zero_iff_mem.mpr hq
    rw [map_sub,map_sub,← IsScalarTower.algebraMap_apply ℂ B A] at er
    exact er
  change e.symm ((Ideal.Quotient.mk q) b.val) = c b
  rw [hd,e.symm.commutes,Algebra.algebraMap_self_apply]

theorem fixed_prod (b : A) : (∏g : G, σ g b) ∈ fixed σ := by
  intro h
  rw [map_prod]
  have step (g : G) : σ h (σ g b)=σ (h*g) b := by rw [map_mul]; rfl
  simp only [step]
  exact Equiv.prod_comp (Equiv.mulLeft h) (fun g => σ g b)

theorem restrict_fiber (u v : Character A) :
    restrict σ u = restrict σ v ↔ ∃g, v=translate σ u g := by
  constructor
  · intro e
    by_contra! neq
    have diff (g : G) : ∃ a : A, v a ≠ translate σ u g a := by
      by_contra! ne
      exact neq g (AlgHom.ext ne)
    choose a ha using diff
    let b (g : G) : A :=
      algebraMap ℂ A ((translate σ u g (a g)-v (a g))⁻¹) * (a g-algebraMap ℂ A (v (a g)))
    have hV (g : G) : v (b g)=0 := by
      dsimp only [b]
      rw [map_mul,map_sub,v.commutes,v.commutes,Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply,sub_self,mul_zero]
    have hU (g : G) : translate σ u g (b g)=1 := by
      dsimp only [b]
      rw [map_mul,map_sub,(translate σ u g).commutes,(translate σ u g).commutes,
        Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (ha g).symm)
    let z := 1 - ∏g : G, (1-b g)
    have hzV : v z=0 := by simp [z,hV]
    have hzU (g : G) : translate σ u g z=1 := by
      unfold z
      rw [map_sub,map_one,map_prod,sub_eq_self]
      exact Finset.prod_eq_zero (Finset.mem_univ g)
        (by rw [map_sub,map_one,hU,sub_self])
    let r : fixed σ := ⟨∏g : G, σ g z,fixed_prod σ z⟩
    have lhs : restrict σ u r=1 := by
      change u (∏g : G, σ g z)=1
      rw [map_prod]
      simp only [show ∀g, u (σ g z)=1 from hzU,Finset.prod_const_one]
    have rhs : restrict σ v r=0 := by
      change v (∏g : G, σ g z)=0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1:G)) (by simpa using! hzV)
    exact one_ne_zero (lhs.symm.trans ((AlgHom.congr_fun e r).trans rhs))
  · rintro ⟨g,rfl⟩
    exact (restrict_translate σ u g).symm

def orbitSetoid : Setoid (Character A) where
  r u v := ∃ g, v=translate σ u g
  iseqv := by
    refine ⟨fun u => ⟨1,(translate_one σ u).symm⟩,?_,?_⟩
    · rintro _ _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [←translate_mul,mul_inv_cancel,translate_one]⟩
    · rintro _ _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨g*h,(translate_mul σ _ _ _).symm⟩

end LeanK6.SphereDescent
end
