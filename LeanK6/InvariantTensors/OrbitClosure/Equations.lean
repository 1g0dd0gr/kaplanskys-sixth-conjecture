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

public import LeanK6.InvariantTensors.TensorOrbits.Coaction

/-! # Equations of a mixed-tensor orbit and its closure (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit Split MvPolynomial

variable {I J k : Type*} [Field k] (d : I → ℕ) (s t : J → List I)
    (x y : Coefficient d s t → k)

def OnClosure : Prop :=
  ∀ P : MvPolynomial (Coefficient d s t) k,
    (∀ g, IsGauge d g → eval (transformed d s t x g) P = 0) → eval y P = 0

theorem translate (h : OnClosure d s t x y)
    (g : GaugeIndex d → k) (hg : IsGauge d g) :
    OnClosure d s t x (transformed d s t y g) := by
  intro P hP
  let Q := moved d s t C X (C ∘ g) P
  have he (z : Coefficient d s t → k) : eval z Q = eval (transformed d s t z g) P := by
    have hc : (eval z).comp C = RingHom.id k := RingHom.ext fun _ => eval_C _
    have hx : eval z ∘ X = z := funext fun _ => eval_X _
    have hg' : eval z ∘ (C ∘ g) = g := funext fun _ => eval_C _
    rw [show Q = moved d s t C X (C ∘ g) P from rfl,moved_map,hc,hx,hg']
    rfl
  rw [← he]
  apply h
  intro u hu
  rw [he,transformed_compose,hP _ (compose_ok d hg hu)]

variable [Fintype I]

theorem coordinates (ι : k →+* k) (hι : ι = RingHom.id k)
    (g : GaugeIndex d → k) (hg : IsGauge d g)
    (P : MvPolynomial (Coefficient d s t) k) :
    point d ι g hg (restriction d s t k x P) =
      eval (transformed d s t x g) P := by
  rw [restriction_point,hι]
  rfl

variable [Infinite k]

theorem restrict_zero (P : MvPolynomial (Coefficient d s t) k) :
    restriction d s t k x P = 0 ↔ ∀ g, IsGauge d g → eval (transformed d s t x g) P = 0 :=
  mem_ideal_iff d s t k x (RingHom.id k) P

theorem kernel_le (h : OnClosure d s t x y) :
    RingHom.ker (restriction d s t k x).rangeRestrict.toRingHom ≤
      RingHom.ker (restriction d s t k y).rangeRestrict.toRingHom := by
  intro P hP
  have hx : restriction d s t k x P = 0 :=
    congrArg (fun z : model d s t k x => (z : Coord d k)) (show
      (restriction d s t k x).rangeRestrict P = 0 from hP)
  change (restriction d s t k y).rangeRestrict P = 0
  apply Subtype.ext
  exact (restrict_zero d s t y P).mpr fun g hg =>
    translate d s t x y h g hg P ((restrict_zero d s t x P).mp hx)

def onto (h : OnClosure d s t x y) : model d s t k x →ₐ[k] model d s t k y :=
  AlgHom.liftOfSurjective (restriction d s t k x).rangeRestrict
    (restriction d s t k x).rangeRestrict_surjective
    (restriction d s t k y).rangeRestrict (kernel_le d s t x y h)

theorem onto_apply (h : OnClosure d s t x y) (P : MvPolynomial (Coefficient d s t) k) :
    onto d s t x y h ((restriction d s t k x).rangeRestrict P) =
      (restriction d s t k y).rangeRestrict P :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

theorem onto_surj (h : OnClosure d s t x y) : Function.Surjective (onto d s t x y h) := by
  intro z
  obtain ⟨P,rfl⟩ := (restriction d s t k y).rangeRestrict_surjective z
  exact ⟨_,onto_apply d s t x y h P⟩

end LeanK6.Closure
