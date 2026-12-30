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

public import LeanK6.Moduli.Stacks.EtaleCharts.AlgebraicEtaleTangent
public import LeanK6.Moduli.Stacks.EtaleCharts.Formal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial AlgebraicSmooth

open AlgebraicEtale LeanK6.Divisibility.Algebraic.Affine

variable {S T : Affine} {n m : ℕ} {f : Regular S T}
variable {B : Type} [CommRing B] [Algebra ℂ B] {J : Ideal B}

theorem AlgebraicEtale.mod_eq {x y : S.Pt B}
    (e : push (Ideal.Quotient.mkₐ ℂ J) x = push (Ideal.Quotient.mkₐ ℂ J) y) :
    ∀ i, x.val i - y.val i ∈ J :=
  fun i => Ideal.Quotient.eq.mp (congrArg (fun z : S.Pt (B ⧸ J) => z.val i) e)

theorem Etale.lift_unique (hf : Etale f) (hJ : J ^ 2 = ⊥) {x z : S.Pt B}
    (e : f.app x = f.app z)
    (p : push (Ideal.Quotient.mkₐ ℂ J) x = push (Ideal.Quotient.mkₐ ℂ J) z) : x = z := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply tangent_injective hf x _ (difference hJ (mod_eq p))
  intro i
  have h := taylor (v := x.val - z.val) hJ x.val (mod_eq p) (f.pol i)
  rw [sub_sub_cancel] at h
  have h' : aeval x.val (f.pol i) = aeval z.val (f.pol i) :=
    congrArg (fun y : T.Pt B => y.val i) e
  rw [← h'] at h
  exact (sub_eq_self.mp h.symm)

theorem Etale.lift_square (hf : Etale f) (hs : Smooth S n) (ht : Smooth T m)
    (hJ : J ^ 2 = ⊥) {a : S.Pt (B ⧸ J)} {y : T.Pt B}
    (e : push (Ideal.Quotient.mkₐ ℂ J) y = f.app a) :
    ∃ z : S.Pt B, f.app z = y ∧ push (Ideal.Quotient.mkₐ ℂ J) z = a := by
  obtain ⟨x,hx⟩ := hs.liftPoint J hJ a
  have hw : ∀ i, (f.app x).val i - y.val i ∈ J := by
    apply mod_eq
    rw [f.push_app,hx,e]
  obtain ⟨v,hv,tv,he⟩ := tangent_surjective hf hs ht hJ x
    ((f.app x).val - y.val) hw (difference hJ hw)
  refine ⟨⟨_,translate hJ x hv tv⟩,Subtype.ext (funext fun i => ?_),?_⟩
  · change aeval (x.val-v) (f.pol i) = y.val i
    have g : jac x.val (f.pol i) v = aeval x.val (f.pol i) - y.val i := congrFun he i
    rw [taylor hJ _ hv,g,sub_sub_cancel]
  · rw [← hx]
    apply Subtype.ext
    funext i
    apply Ideal.Quotient.eq.mpr
    change x.val i - v i - x.val i ∈ J
    rw [sub_right_comm,sub_self,zero_sub]
    exact J.neg_mem (hv i)

theorem Regular.finitePresentation (f : Regular S T) :
    f.pullCoord.toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap ℂ T.Coord)
  · rw [show f.pullCoord.toRingHom.comp (algebraMap ℂ T.Coord) = algebraMap ℂ S.Coord
        from f.pullCoord.comp_algebraMap,RingHom.finitePresentation_algebraMap]
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  · rw [RingHom.finiteType_algebraMap]
    infer_instance

theorem Etale.formallyUnramified (hf : Etale f) : f.pullCoord.toRingHom.FormallyUnramified := by
  let := f.pullCoord.toRingHom.toAlgebra
  have : IsScalarTower ℂ T.Coord S.Coord :=
    IsScalarTower.of_algebraMap_eq fun c => (f.pullCoord.commutes c).symm
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro A _ _ I hI u v h
  let := Algebra.compHom A (algebraMap ℂ T.Coord)
  have : IsScalarTower ℂ T.Coord A := IsScalarTower.of_algebraMap_eq
    (R := ℂ) (S := T.Coord) (A := A) (fun _ => rfl)
  apply AlgHom.restrictScalars_injective ℂ
  apply coord_ext
  apply hf.lift_unique hI
  · apply evaluate_injective
    rw [← f.evaluate_pullCoord,← f.evaluate_pullCoord,
      evaluate_push_universal,evaluate_push_universal]
    exact AlgHom.ext fun r => (u.commutes r).trans (v.commutes r).symm
  · apply evaluate_injective
    rw [← comp_evaluate,evaluate_push_universal,← comp_evaluate,evaluate_push_universal]
    exact AlgHom.ext fun r => AlgHom.congr_fun h r

theorem Etale.formallySmooth (hf : Etale f) (hs : Smooth S n) (ht : Smooth T m) :
    f.pullCoord.toRingHom.FormallySmooth := by
  let := f.pullCoord.toRingHom.toAlgebra
  have : IsScalarTower ℂ T.Coord S.Coord :=
    IsScalarTower.of_algebraMap_eq fun c => (f.pullCoord.commutes c).symm
  apply Algebra.FormallySmooth.of_comp_surjective
  intro A _ _ I hI u
  let := Algebra.compHom A (algebraMap ℂ T.Coord)
  have : IsScalarTower ℂ T.Coord A := IsScalarTower.of_algebraMap_eq
    (R := ℂ) (S := T.Coord) (A := A) (fun _ => rfl)
  let g := IsScalarTower.toAlgHom ℂ T.Coord A
  let a := push (u.restrictScalars ℂ) S.universal
  let y := push g T.universal
  have hy : push (Ideal.Quotient.mkₐ ℂ I) y = f.app a := by
    apply evaluate_injective
    rw [← comp_evaluate,← f.evaluate_pullCoord]
    unfold a y
    rw [evaluate_push_universal,evaluate_push_universal]
    exact AlgHom.ext fun r => (u.commutes r).symm
  obtain ⟨z,hz,hz'⟩ := hf.lift_square hs ht hI hy
  have h : (evaluate z).comp f.pullCoord = g := by
    rw [f.evaluate_pullCoord,hz]
    exact evaluate_push_universal g
  have h' : (Ideal.Quotient.mkₐ ℂ I).comp (evaluate z) = u.restrictScalars ℂ := by
    rw [comp_evaluate,hz']
    exact evaluate_push_universal _
  let w : S.Coord →ₐ[T.Coord] A :=
    { toRingHom := (evaluate z).toRingHom, commutes' := fun r => AlgHom.congr_fun h r }
  exact ⟨w,AlgHom.ext fun r => AlgHom.congr_fun h' r⟩

theorem Etale.formallyEtale (hf : Etale f) (hs : Smooth S n) (ht : Smooth T m) :
    f.pullCoord.toRingHom.FormallyEtale := by
  let := f.pullCoord.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨hf.formallyUnramified,hf.formallySmooth hs ht⟩

theorem Etale.iff_formallyEtale (f : Regular S T) (hs : Smooth S n) (ht : Smooth T m) :
    Etale f ↔ f.pullCoord.toRingHom.FormallyEtale :=
  ⟨fun hf => hf.formallyEtale hs ht,Etale.of_formallyEtale f⟩

theorem Etale.ringHomEtale (hf : Etale f) (hs : Smooth S n) (ht : Smooth T m) :
    f.pullCoord.toRingHom.Etale := by
  let := f.pullCoord.toRingHom.toAlgebra
  exact ⟨hf.formallyEtale hs ht,f.finitePresentation⟩

theorem Etale.iff_ringHomEtale (f : Regular S T) (hs : Smooth S n) (ht : Smooth T m) :
    Etale f ↔ f.pullCoord.toRingHom.Etale :=
  ⟨fun hf => hf.ringHomEtale hs ht,Etale.of_ringHomEtale f⟩

end LeanK6.Divisibility.Algebraic
end
