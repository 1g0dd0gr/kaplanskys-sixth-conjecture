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

public import LeanK6.Rigidity.Cohomology.Sphere.Discriminant
public import LeanK6.Rigidity.Cohomology.Sphere.Fixed
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Adjoining a root from a separated finite orbit

Interpolation on the orbit is unique over a commutative ring because every
factor in the Vandermonde determinant is a unit. Uniqueness then descends
the coefficients to the base ring.
-/

open Polynomial

namespace LeanK6.SphereDescent

private theorem orbit_interpolate {I A : Type} [CommRing A] {n : ℕ}
    (e : I ≃ Fin n) (v : I → A) (sep : ∀ i j, i ≠ j → IsUnit (v i - v j)) (y : I → A) :
    ∃! c : Fin n → A, ∀ i, (∑ j : Fin n, v i ^ j.val * c j) = y i := by
  let M := Matrix.vandermonde (fun i : Fin n => v (e.symm i))
  have hM : IsUnit M := by
    unfold M
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
    intro i
    refine IsUnit.prod_iff.mpr ?_
    intro j hj
    exact sep _ _ (e.symm.injective.ne (Finset.mem_Ioi.mp hj).ne')
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (fun i => y (e.symm i))
  refine ⟨c, ?_, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    exact congrFun hc k
  · intro d hd
    apply Matrix.mulVec_injective_of_isUnit hM
    rw [hc]
    exact funext fun i => hd (e.symm i)

private theorem orbit_coordinates {G B A : Type} [Group G] [CommRing B] [CommRing A]
    [Algebra B A] {n : ℕ} (e : G ≃ Fin n) (σ : G →* (A ≃ₐ[B] A))
    (inj : Function.Injective (algebraMap B A))
    (fix : ∀ x : A, (∀ g : G, σ g x = x) → ∃ b : B, algebraMap B A b = x)
    (a : A) (sep : ∀ g h : G, g ≠ h → IsUnit (σ g a - σ h a)) :
    Function.Bijective (fun b : Fin n → B => ∑ j : Fin n, a ^ j.val * algebraMap B A (b j)) := by
  rw [Function.bijective_iff_existsUnique]
  intro x
  obtain ⟨c, hc, unique⟩ := orbit_interpolate e (fun g => σ g a) sep (fun g => σ g x)
  -- Acting by g permutes the rows by left multiplication.
  have fixed (g : G) : (fun j => σ g (c j)) = c := by
    apply unique
    intro k
    obtain ⟨h, rfl⟩ : ∃ h, g * h = k := ⟨g⁻¹ * k, mul_inv_cancel_left g k⟩
    simpa only [map_sum, map_mul, map_pow, AlgEquiv.mul_apply] using congrArg (σ g) (hc h)
  choose b hb using fun j => fix (c j) (fun g => congrFun (fixed g) j)
  refine ⟨b, ?_, ?_⟩
  · simpa only [hb, map_one, AlgEquiv.one_apply] using hc 1
  · intro d hd
    have he : (fun j => algebraMap B A (d j)) = c := by
      apply unique
      intro g
      simpa only [map_sum, map_mul, map_pow, AlgEquiv.commutes] using congrArg (σ g) hd
    funext j
    exact inj ((congrFun he j).trans (hb j).symm)

/-- A separated orbit with the given fixed ring and monic orbit polynomial
presents the algebra by adjoining one root. -/
theorem adjoin_orbit {G B A : Type} [Group G] [Fintype G] [CommRing B] [CommRing A]
    [Nontrivial A] [Algebra B A] (σ : G →* (A ≃ₐ[B] A))
    (inj : Function.Injective (algebraMap B A))
    (fix : ∀ x : A, (∀ g : G, σ g x = x) → ∃ b : B, algebraMap B A b = x)
    (a : A) (sep : ∀ g h : G, g ≠ h → IsUnit (σ g a - σ h a))
    (q : B[X]) (mon : q.Monic)
    (fac : q.map (algebraMap B A) = ∏ g : G, (X - C (σ g a))) :
    ∃ e : AdjoinRoot q ≃ₐ[B] A, e (AdjoinRoot.root q) = a := by
  have ha : aeval a q = 0 := by
    rw [← eval_map_algebraMap, fac, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
    simp
  have hd : Fintype.card G = q.natDegree := by
    rw [← mon.natDegree_map (algebraMap B A), fac, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ]
  let φ := AdjoinRoot.liftAlgHom q (Algebra.ofId B A) a ha
  have hroot : φ (AdjoinRoot.root q) = a := by simp [φ]
  refine ⟨AlgEquiv.ofBijective φ ?_, hroot⟩
  -- In the power basis of the quotient, evaluation is the coordinate map above.
  let p := AdjoinRoot.powerBasis' mon
  apply (Function.Bijective.of_comp_iff φ p.basis.equivFun.symm.bijective).mp
  have hcomp : (φ ∘ p.basis.equivFun.symm) =
      fun b : Fin p.dim → B => ∑ j : Fin p.dim, a ^ j.val * algebraMap B A (b j) := by
    funext b
    rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [p.basis_eq_pow, Algebra.smul_def, map_mul, φ.commutes, map_pow,
      show φ p.gen = a from hroot, mul_comm]
  rw [hcomp]
  exact orbit_coordinates (Fintype.equivFinOfCardEq hd) σ inj fix a sep

end LeanK6.SphereDescent

/-!
# Smoothness on a principal open cover

The vanishing of the first cotangent homology and flatness of the module of
differentials can be checked on the same cover. Finite presentation turns
flatness of the differentials into projectivity.
-/

namespace LeanK6.SphereDescent

/-- A finitely presented algebra is smooth if every maximal ideal has a
principal open neighbourhood on which the algebra is formally smooth. -/
theorem patch_smooth {k B : Type} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FinitePresentation k B]
    (h : ∀ m : Ideal B, ∀ [m.IsMaximal],
      ∃ d : B, d ∉ m ∧ Algebra.FormallySmooth k (Localization.Away d)) :
    Algebra.Smooth k B := by
  let s : Set B := {d | Algebra.FormallySmooth k (Localization.Away d)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨d, hd, hsm⟩ := h m
    exact hd (hle (Ideal.subset_span (show d ∈ s from hsm)))
  refine ⟨⟨?_, ?_⟩, inferInstance⟩
  · have : Module.Flat B Ω[B⁄k] := by
      refine Module.flat_of_isLocalized_span B Ω[B⁄k] s hs _
        (fun d ↦ KaehlerDifferential.map k k B (Localization.Away d.1)) ?_
      intro d
      have : Algebra.FormallySmooth k (Localization.Away d.1) := d.2
      apply (Module.flat_iff_of_isLocalization (Localization.Away d.1)
        (Submonoid.powers d.1) _).mp
      infer_instance
    exact Module.Flat.projective_of_finitePresentation
  · constructor
    intro x y
    refine Module.eq_of_isLocalized_span s hs _
      (fun d ↦ Algebra.H1Cotangent.map k k B (Localization.Away d.1)) x y ?_
    intro d
    have : Algebra.FormallySmooth k (Localization.Away d.1) := d.2
    exact Subsingleton.elim _ _

end LeanK6.SphereDescent

namespace LeanK6.SphereDescent

open Polynomial

/-- The fixed algebra of a finite group acting on a finite type complex algebra
is finitely presented over ℂ. -/
theorem fixed_finite_presentation {G A : Type} [Group G] [Fintype G] [CommRing A]
    [Algebra ℂ A] (σ : G →* (A ≃ₐ[ℂ] A)) [Algebra.FiniteType ℂ A] :
    Algebra.FinitePresentation ℂ (fixed σ) := by
  -- The monic orbit polynomial of each element gives integrality over the fixed algebra.
  have hfin : Module.Finite (fixed σ) A :=
    Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨isIntegral_fixed σ, Algebra.FiniteType.of_restrictScalars_finiteType ℂ (fixed σ) A⟩
  -- Apply Artin–Tate to the tower ℂ → fixed σ → A, then use that ℂ is Noetherian.
  exact Algebra.FinitePresentation.of_finiteType.mp
    ⟨fg_of_fg_of_fg ℂ (fixed σ) A Algebra.FiniteType.out hfin.fg_top Subtype.val_injective⟩

end LeanK6.SphereDescent

noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 5900
set_option maxRecDepth 4800
variable {G A:Type} [Group G] [Fintype G] [CommRing A] [Algebra ℂ A]
  (σ:G→*(A≃ₐ[ℂ]A))

def sheet (a:A):fixed σ:=⟨denom σ a,denom_fix σ a⟩

theorem cover_sheet (free:∀g:G,g≠1→Ideal.span (Set.range fun a=>σ g a - a)=⊤)
    (p:Ideal (fixed σ)) [p.IsMaximal] : ∃a:A,sheet σ a∉p:=by
  let : Algebra.IsIntegral (fixed σ) A:=isIntegral_fixed σ
  have hp:(⊥:Ideal A).comap (algebraMap (fixed σ) A) ≤ p:=by
    change RingHom.ker (algebraMap (fixed σ) A) ≤ p
    rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
    exact bot_le
  obtain ⟨q,hq,hqp⟩:= Ideal.exists_ideal_over_maximal_of_isIntegral (S:=A) p hp
  let : q.IsMaximal:=hq
  obtain ⟨a,ha⟩:=denom_not_zero σ (Ideal.Quotient.mkₐ ℂ q) free
  refine ⟨a,fun m=>ha (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)⟩
  change algebraMap (fixed σ) A (sheet σ a)∈q
  rw [←hqp] at m
  exact m

variable (d:fixed σ) (C D:Type) [CommRing C] [CommRing D]
  [Algebra (fixed σ) C] [Algebra A D] [Algebra C D]
  (sq:∀b:fixed σ,algebraMap C D (algebraMap (fixed σ) C b) = algebraMap A D b.val)
  [IsLocalization.Away d C] [IsLocalization.Away d.val D]
open IsLocalization

include sq d in
theorem local_inj : Function.Injective (algebraMap C D):=by
  have : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers d)) D:=by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact (inferInstance : IsLocalization.Away d.val D)
  have eq : algebraMap C D = @algebraMap C D _ _ (localizationAlgebra (Submonoid.powers d) A):=by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext b
    exact (sq b).trans (IsLocalization.map_eq (T:=Algebra.algebraMapSubmonoid A (Submonoid.powers d))
      (Submonoid.powers d).le_comap_map b).symm
  rw [eq]
  exact localizationAlgebra_injective (M:=Submonoid.powers d) (S:=A) C D Subtype.val_injective

theorem local_keep (g:G) :
    (Submonoid.powers d.val).map (σ g).toRingEquiv.toMonoidHom = Submonoid.powers d.val:=by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (d.property g)

def local_shift (g:G):D ≃+* D:=
  ringEquivOfRingEquiv D D (σ g).toRingEquiv (local_keep σ d g)

theorem local_action_apply (g:G) (x:A) :
    local_shift σ d D g (algebraMap A D x) = algebraMap A D (σ g x) :=
  ringEquivOfRingEquiv_eq (local_keep σ d g) x

include sq in
theorem local_comm (g:G) (x:C) :
    local_shift σ d D g (algebraMap C D x)=algebraMap C D x:=by
  have h : (local_shift σ d D g).toRingHom.comp (algebraMap C D)=algebraMap C D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext b
    change local_shift σ d D g (algebraMap C D (algebraMap (fixed σ) C b)) =
      algebraMap C D (algebraMap (fixed σ) C b)
    rw [sq b,local_action_apply,b.property g]
  exact DFunLike.congr_fun h x

def localAct : G→*(D≃ₐ[C]D) where
  toFun g := AlgEquiv.ofCommutes (local_shift σ d D g) (local_comm σ d C D sq g)
  map_one' := by
    have k:(local_shift σ d D 1).toRingHom=RingHom.id D:= by
      apply IsLocalization.ringHom_ext (Submonoid.powers d.val)
      ext x
      exact (local_action_apply σ d D 1 x).trans (by rw [map_one];rfl)
    exact AlgEquiv.ext (fun x=>DFunLike.congr_fun k x)
  map_mul' g h :=by
    have k:(local_shift σ d D (g*h)).toRingHom=(local_shift σ d D g).toRingHom.comp
        (local_shift σ d D h).toRingHom:=by
      apply IsLocalization.ringHom_ext (Submonoid.powers d.val)
      ext x
      change local_shift σ d D (g*h) (algebraMap A D x)=
        local_shift σ d D g (local_shift σ d D h (algebraMap A D x))
      rw [local_action_apply,local_action_apply,local_action_apply,map_mul]
      rfl
    exact AlgEquiv.ext (fun x=>DFunLike.congr_fun k x)

theorem localAct_on (g:G) (x:A) :
    localAct σ d C D sq g (algebraMap A D x) = algebraMap A D (σ g x):=
  local_action_apply σ d D g x

end LeanK6.SphereDescent
end
noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 5900
set_option maxRecDepth 4800
variable {G A:Type} [Group G] [Fintype G] [CommRing A] [Algebra ℂ A]
  (σ:G→*(A≃ₐ[ℂ]A))

variable (d:fixed σ) (C D:Type) [CommRing C] [CommRing D]
  [Algebra (fixed σ) C] [Algebra A D] [Algebra C D]
  (sq:∀b:fixed σ,algebraMap C D (algebraMap (fixed σ) C b) = algebraMap A D b.val)
  [IsLocalization.Away d C] [IsLocalization.Away d.val D]

open IsLocalization

def mean (a:A):fixed σ :=
  ⟨algebraMap ℂ A ((Fintype.card G:ℂ)⁻¹) * ∑g,σ g a,by
    intro h
    rw [map_mul,AlgEquiv.commutes,map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g=>by simp [map_mul])⟩

theorem mean_image (a:A) (h:∀g,algebraMap A D (σ g a)=algebraMap A D a) :
    algebraMap A D (mean σ a).val = algebraMap A D a:=by
  change algebraMap A D (_ * ∑g,σ g a) = _
  rw [map_mul,map_sum]
  have c: (Fintype.card G:ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←mul_assoc,← map_natCast (algebraMap A D),←map_mul,← map_natCast (algebraMap ℂ A),
    ←map_mul (algebraMap ℂ A),inv_mul_cancel₀ c,map_one,map_one,one_mul]

theorem local_fixed (x:D) (hit:∀g,localAct σ d C D sq g x=x):
    ∃y:C,algebraMap C D y=x:=by
  obtain ⟨n,a,ea⟩:=Away.surj d.val x
  have h (g:G):algebraMap A D (σ g a)=algebraMap A D a:=by
    rw [← localAct_on σ d C D sq g a,←ea,map_mul,map_pow,hit,localAct_on,d.property g]
  have u:(IsUnit ((algebraMap (fixed σ) C d)^n)) :=
    (Away.algebraMap_isUnit d).pow n
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv.mp u
  refine ⟨algebraMap (fixed σ) C (mean σ a) * z,?_⟩
  rw [map_mul,sq,mean_image σ D a h,←ea, mul_assoc,←sq d,←map_pow,←map_mul,hz,map_one,mul_one]

theorem local_units (a:A) [IsLocalization.Away (denom σ a) D] (g h:G) (ne:g≠h):
    IsUnit (algebraMap A D (σ g a) - algebraMap A D (σ h a)):=by
  rw [←map_sub]
  apply isUnit_of_dvd_unit _ (Away.algebraMap_isUnit (denom σ a))
  apply _root_.map_dvd
  unfold denom
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ g))
  exact (by simpa only [ite_eq_right ne] using
    Finset.dvd_prod_of_mem (fun v:G => if g=v then 1 else σ g a - σ v a) (Finset.mem_univ h))

theorem local_factor (a:A):
    ((orbitPoly σ a).map (algebraMap (fixed σ) C)).map (algebraMap C D) =
      ∏g:G,(X-Polynomial.C (localAct σ d C D sq g (algebraMap A D a))) :=by
  have k:(algebraMap C D).comp (algebraMap (fixed σ) C) =
      (algebraMap A D).comp (fixed σ).val.toRingHom :=RingHom.ext sq
  rw [Polynomial.map_map,k,←Polynomial.map_map,orbitPoly_map,Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C,localAct_on]

end LeanK6.SphereDescent
end
noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5900
set_option maxRecDepth 4800
variable {G A:Type} [Group G] [Fintype G] [CommRing A] [Algebra ℂ A]
  (σ:G→*(A≃ₐ[ℂ]A))

open IsLocalization
section
variable (a:A) (B D:Type) [CommRing B] [CommRing D] [Nontrivial D]
  [Algebra (fixed σ) B] [Algebra A D] [Algebra B D] [Algebra ℂ B] [Algebra ℂ D]
  [IsScalarTower ℂ A D]
  (sq₀:∀z:ℂ,algebraMap ℂ D z = algebraMap B D (algebraMap ℂ B z))
  (sq:∀b:fixed σ,algebraMap B D (algebraMap (fixed σ) B b) = algebraMap A D b.val)
  [IsLocalization.Away (sheet σ a) B] [IsLocalization.Away (denom σ a) D]
include a D sq₀ sq in
theorem smooth_chart [Algebra.FormallySmooth ℂ A] : Algebra.FormallySmooth ℂ B:=by
  let : IsScalarTower ℂ B D := IsScalarTower.of_algebraMap_eq sq₀
  let : Nontrivial B:= (algebraMap B D).domain_nontrivial
  let q: B[X]:=(orbitPoly σ a).map (algebraMap (fixed σ) B)
  have mon:q.Monic:=(orbitPoly_monic σ a).map _
  let : IsLocalization.Away (sheet σ a).val D := (inferInstance : IsLocalization.Away (denom σ a) D)
  let τ:=localAct σ (sheet σ a) B D sq
  have sep (g h:G) (ne:g≠h):IsUnit (τ g (algebraMap A D a) - τ h (algebraMap A D a)):=by
    unfold τ
    rw [localAct_on,localAct_on]
    exact local_units σ D a g h ne
  have f : q.map (algebraMap B D) = ∏ g:G,(X-C (τ g (algebraMap A D a))) :=
    local_factor σ (sheet σ a) B D sq a
  obtain ⟨e,_⟩:=adjoin_orbit τ (local_inj σ (sheet σ a) B D sq)
    (local_fixed σ (sheet σ a) B D sq) (algebraMap A D a) sep q mon f
  have pos : 0<q.natDegree:=by
    rw [←mon.natDegree_map (algebraMap B D),f,natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ]
    exact Fintype.card_pos
  let : Algebra.FormallySmooth A D:=Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (denom σ a))
  let : Algebra.FormallySmooth ℂ D:=Algebra.FormallySmooth.comp ℂ A D
  exact smooth_of_adjoinRoot q mon pos (Algebra.FormallySmooth.of_equiv (e.symm.restrictScalars ℂ))
end

end LeanK6.SphereDescent
end
noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 5900
set_option maxRecDepth 4800
variable {G A:Type} [Group G] [Fintype G] [CommRing A] [Algebra ℂ A]
  (σ:G→*(A≃ₐ[ℂ]A))

open IsLocalization

theorem chart_at (sm:Algebra.FormallySmooth ℂ A) (a:A)
    (p:Ideal (fixed σ)) [p.IsMaximal] (miss:sheet σ a∉p) :
    Algebra.FormallySmooth ℂ (Localization.Away (sheet σ a)):=by
  let d:=sheet σ a
  let M:=Submonoid.powers d
  let B:=Localization M
  let D:=Localization (Algebra.algebraMapSubmonoid A M)
  have : IsLocalization.Away (denom σ a) D:=by
    rw [show denom σ a = algebraMap (fixed σ) A d from rfl,IsLocalization.Away,←Algebra.algebraMapSubmonoid_powers]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid A M) D)
  let : Field ((fixed σ) ⧸ p):=Ideal.Quotient.field p
  have no:Ideal.Quotient.mk p d ≠ 0 :=fun h=>miss (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd:IsUnit (Ideal.Quotient.mk p d):=isUnit_iff_ne_zero.mpr no
  let f:B→+*((fixed σ) ⧸ p):=IsLocalization.Away.lift d hd
  let : Nontrivial B := f.domain_nontrivial
  have sq (b:fixed σ) :algebraMap B D (algebraMap (fixed σ) B b) = algebraMap A D b.val :=
    IsLocalization.map_eq (T:=Algebra.algebraMapSubmonoid A M) M.le_comap_map b
  have : IsLocalization.Away d.val D:=inferInstanceAs (IsLocalization.Away (denom σ a) D)
  have : Nontrivial D := Function.Injective.nontrivial (local_inj σ d B D sq)
  have sq₀ (z:ℂ) : algebraMap ℂ D z = algebraMap B D (algebraMap ℂ B z) := by
    rw [IsScalarTower.algebraMap_apply ℂ (fixed σ) B,sq,IsScalarTower.algebraMap_apply ℂ A D]
    rfl
  exact smooth_chart σ a B D sq₀ sq

theorem chart_cover (sm:Algebra.FormallySmooth ℂ A)
    (free:∀g:G,g≠1→Ideal.span (Set.range fun a=>σ g a - a)=⊤) (p:Ideal (fixed σ)) [p.IsMaximal]:
    ∃d:fixed σ,d∉p ∧ Algebra.FormallySmooth ℂ (Localization.Away d):=by
  obtain ⟨a,ha⟩:=cover_sheet σ free p
  exact ⟨sheet σ a,ha,chart_at σ sm a p ha⟩

end LeanK6.SphereDescent
end
