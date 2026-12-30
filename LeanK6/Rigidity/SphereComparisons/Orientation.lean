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

public import LeanK6.Rigidity.PeriodMaps.Adjoint

@[expose] public section

/-! # Pulling the trace pairing and the trace-zero coefficient through an equivariant isomorphism -/

noncomputable section
open Module LeanK6.PeriodMaps
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

namespace Orientation

variable {k G A B : Type*} [Field k] [Group G]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (σ : G →* Module.End k A) (τ : G →* Module.End k B)
    (F : A ≃ₗ[k] B) (h : ∀ g x, F (σ g x) = τ g (F x))

include h in
theorem symm_equivariant (g : G) (y : B) :
    F.symm (τ g y) = σ g (F.symm y) := by
  apply F.injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

include h in
theorem dual_equivariant (g : G) (f : Dual k B) :
    F.dualMap (Adjoint.dualAction τ g f) = Adjoint.dualAction σ g (F.dualMap f) := by
  apply LinearMap.ext
  intro x
  change f (τ g⁻¹ (F x)) = f (F (σ g⁻¹ x))
  rw [h]

def split : Summand σ τ where
  i := F.toLinearMap
  π := F.symm.toLinearMap
  retract := F.symm_apply_apply
  incl := h
  proj := symm_equivariant σ τ F h

def dualSplit : Summand (Adjoint.dualAction τ) (Adjoint.dualAction σ) :=
  split _ _ F.dualMap (dual_equivariant σ τ F h)

theorem rigid_of_summand {σ : G →* Module.End k A} {τ : G →* Module.End k B}
    (s : Summand σ τ) (vanishing : Rigid τ) : Rigid σ := by
  intro p hp
  let q : Period k G B := {
    T := τ
    b := s.i ∘ p.b
    cross := by
      intro g h
      simp only [Function.comp_apply, p.cross, hp, map_add, s.incl] }
  obtain ⟨v, hv⟩ := vanishing q rfl
  refine ⟨s.π v, fun g => ?_⟩
  have hv' : s.i (p.b g) = v - τ g v := hv g
  have h' := congrArg s.π hv'
  simpa only [hp, map_sub, s.proj, s.retract] using h'

include h in
theorem dual_rigid_iff :
    Rigid (Adjoint.dualAction σ) ↔ Rigid (Adjoint.dualAction τ) :=
  ⟨rigid_of_summand (dualSplit σ τ F h),
    rigid_of_summand (dualSplit τ σ F.symm (symm_equivariant σ τ F h))⟩

section Conjugation

variable {V Z : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]
  (ρ : G →* Module.End k V) (S : A ≃ₗ[k] Module.End k V)
  (inter : ∀ g x, S (σ g x) = Adjoint.conjAction ρ g (S x))

/-- Pull the ordinary trace pairing on endomorphisms back along the disk identification. -/
def traceDual : A ≃ₗ[k] Dual k A :=
  (S.trans (Adjoint.traceDual k V)).trans S.dualMap

theorem traceDual_apply (x y : A) :
    traceDual S x y = LinearMap.trace k V (S x * S y) := rfl

include inter in
theorem traceDual_equivariant (g : G) (x : A) :
    traceDual S (σ g x) = Adjoint.dualAction σ g (traceDual S x) := by
  simp only [traceDual, LinearEquiv.trans_apply, inter, Adjoint.equivariance]
  exact dual_equivariant σ (Adjoint.conjAction ρ) S inter g _

/-- The split inclusion used for a simple constituent in §4.6, with target the dual of the
doubled block. -/
def coefficient [CharZero k] [Nontrivial Z] {π : G →* Module.End k Z}
    (s : Summand π ρ) : Summand (Adjoint.adj π) (Adjoint.dualAction σ) :=
  (Adjoint.coefficient s).trans (dualSplit σ (Adjoint.conjAction ρ) S inter)

end Conjugation
end Orientation

end LeanK6.ColoredSpheres.Braid.RibbonOperators
