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

public import LeanK6.Rigidity.PeriodForms.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic Module
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.BoundaryRigidity.Tangent

variable {A B : Cover} {s : Model A} {t : Model B}
    {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
open ClosedHermitianForm (coords)

theorem Regular.post {w : A.space → A.space → E} (hw : Regular s w) (P : E →ₗ[ℂ] F) :
    Regular s (fun x y => P (w x y)) := by
  obtain ⟨f,hf,df⟩ := hw
  let L := (coords F).toLinearMap.comp (P.comp (coords E).symm.toLinearMap)
  let R := (LinearMap.toContinuousLinearMap L).restrictScalars ℝ
  refine ⟨fun x => P (f x),?_,fun x y => (congrArg P (df x y)).trans (map_sub P _ _)⟩
  have h (x : A.space) : coords F (P (f x)) = R (coords E (f x)) := by
    change _ = coords F (P ((coords E).symm (coords E (f x))))
    rw [LinearEquiv.symm_apply_apply]
  exact (funext h).symm ▸ hf.map R

theorem Regular.integrate {w w' : A.space → A.space → E} (hw : Regular s w)
    (hw' : Regular s w') (eq : ∀ x v, differential s w x v = differential s w' x v)
    (p q : A.space) : w p q = w' p q := by
  obtain ⟨f,hf,df⟩ := hw
  obtain ⟨g,hg,dg⟩ := hw'
  let h := fun x => coords E (f x) - coords E (g x)
  have hh : s.K.Smooth h := fun x => (hf x).sub (hg x)
  have c := ClosedHermitianForm.constant hh (fun x => by
    change fderiv ℝ (fun z => coords E (f (s.K.c x z)) - coords E (g (s.K.c x z))) 0 = 0
    have f' := ((hf.at x (ClosedHermitianForm.centre_mem x)).differentiableAt (by simp)).hasFDerivAt
    have g' := ((hg.at x (ClosedHermitianForm.centre_mem x)).differentiableAt (by simp)).hasFDerivAt
    refine (f'.sub g').fderiv.trans (sub_eq_zero.mpr ?_)
    ext1 v
    rw [← Regular.at_eq hf df,← Regular.at_eq hg dg,eq]) p q
  rw [df,dg]
  apply (coords E).injective
  rw [map_sub,map_sub]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (sub_eq_zero.mpr c)
  unfold h
  abel

theorem Regular.integrate_pull {w : A.space → A.space → E}
    (hw : Regular s w) (ρ : B.group →* End ℂ F) (ss : Semisimple ρ) (a : H1 ρ)
    (f : Cover.Map A B) (hf : theory.Alg s t f) (P : E →ₗ[ℂ] ℂ) (Q : F →ₗ[ℂ] ℂ)
    (eq : ∀ x v, P (differential s w x v) = Q (pullForm f hf (t.form ρ a) x v))
    (p q : A.space) : P (w p q) = Q (t.form ρ a (f.map p) (f.map q)) := by
  have hz := regular s (ρ.comp f.hom) (theory.semisimple hf ρ ss) (restrict ρ f.hom a)
  refine Eq.trans ?_ (congrArg Q (theory.pull hf ρ ss a p q))
  apply (hw.post P).integrate (hz.post Q)
  intro x v
  refine (hw.map P (w' := fun x y => P (w x y)) (fun _ _ => rfl) x v).trans ((eq x v).trans ?_)
  rw [pullForm_eq f hf ρ ss]
  exact (hz.map Q (w' := fun x y => Q (s.form (ρ.comp f.hom) (restrict ρ f.hom a) x y))
    (fun _ _ => rfl) x v).symm

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
