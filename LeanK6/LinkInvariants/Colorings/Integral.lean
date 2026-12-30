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

public import LeanK6.LinkInvariants.Framing.Trace
public import LeanK6.LinkInvariants.Colorings.Additivity
public import LeanK6.LinkInvariants.ColorExpansion.Additivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400

namespace LeanK6.Divisibility.ClosedBraids
open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.Statements LeanK6.IntegralTensors.RegularMeridian
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit LeanK6.AllWords
open LeanK6.Exhaust LeanK6.TracePairing LeanK6.Statements.Links

variable (p : ℕ) [Fact p.Prime] {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (T : Crossing (PadicAlgCl p) J)

def BraidValueIntegral : Prop :=
  ∀ (q : List (Fin n)) (β : DiskBraids.colored q) (θ : PadicAlgCl p) (r : ℕ), 0 < r → θ ^ r = 1 →
    AtLeast (finiteValue p) 0 (θ * term ρ T ⟨q,β⟩)

variable {p ρ T}

theorem BraidValueIntegral.moves (h : BraidValueIntegral p ρ T) : BraidIntegral p ρ T := by
  intro q f hf θ r hr hθ
  obtain ⟨β,hβ⟩ := artinLoops_surj (letter ρ) T q ⟨f,hf⟩
  rw [← show (artinLoops ρ T q β).val = f from congrArg Subtype.val hβ]
  exact h q β θ r hr hθ

variable [∀ i, NeZero (d i)] (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))

open SphericalLinks LinkApprox

theorem simple_sphere_integral (X : Class (Fin n)) (h : BraidValueIntegral p ρ T) :
    AtLeast (finiteValue p) 0 (evaluate ρ T hs (Code.simple ρ) X) := by
  obtain ⟨S,q,u,_,_,ht⟩ := geometric_trace ρ T hs (core X)
  obtain ⟨θ,hθ,he⟩ := ht X rfl
  obtain ⟨r,hr,hpow⟩ := hθ.torsion
  rw [he]
  exact h q (artin q (SpatialBraid.loopClass u)) θ r hr hpow

theorem simple_integral (L : FramedLink (Fin n)) (h : BraidValueIntegral p ρ T) :
    AtLeast (finiteValue p) 0 (L.value (Code.simple ρ) T hs ρ) := by
  obtain ⟨X,u⟩ := all_diagrams L
  rw [← evaluate_diagram ρ T hs (Code.simple ρ) u]
  exact simple_sphere_integral hs X h

variable {A : Type} {N : A → ℕ} (P : ∀ i, J →ₐ[PadicAlgCl p]
      Matrix (Fin (N i)) (Fin (N i)) (PadicAlgCl p))

def IntegralOnSphere (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (T : Crossing (PadicAlgCl p) J)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J)))
    (P : ∀ i, J →ₐ[PadicAlgCl p] Matrix (Fin (N i)) (Fin (N i)) (PadicAlgCl p)) : Prop :=
  ∀ X : Class A, 0 ≤ localValue p (evaluate ρ T hs P X) ∧
    (count X = 0 → evaluate ρ T hs P X = 1)

theorem sphere_integral (h : BraidValueIntegral p ρ T) : IntegralOnSphere ρ T hs P := by
  intro X
  refine ⟨?_,evaluate_empty ρ T hs P⟩
  induction X using class_induction with
  | @h C inst L F a =>
    let := Fintype.ofFinite C
    let S := fun c => Classical.choice (Colors.summands ρ (P c))
    rw [ColorExpansion.component_sum S T hs F a,local_iff]
    apply Finset.sum_induction _ (AtLeast (finiteValue p) 0) (finiteValue_nonarch p 0) (Or.inl rfl)
    intro j _
    exact simple_sphere_integral hs (classOf F (ColorExpansion.colors S a j)) h

theorem IntegralOnSphere.diagrams (h : IntegralOnSphere ρ T hs P) :
    (∀ D : FramedLink A, 0 ≤ localValue p (D.value P T hs ρ)) ∧
      (FramedLink.none A).value P T hs ρ = 1 := by
  refine ⟨fun D => ?_, Links.value_none P T hs ρ⟩
  obtain ⟨X,hD⟩ := all_diagrams D
  rw [← evaluate_diagram ρ T hs P hD]
  exact (h X).1

theorem IntegralOnSphere.values (h : IntegralOnSphere ρ T hs P) (X : Class A) :
    (∃! z, RibbonValue ρ T hs P X z) ∧
    (∀ z, RibbonValue ρ T hs P X z → 0 ≤ localValue p z) ∧
    (count X = 0 → ∀ z, RibbonValue ρ T hs P X z ↔ z = 1) := by
  refine ⟨ribbon_unique ρ T hs P X,fun z hz => ?_,fun e z => ?_⟩
  · rw [(ribbon_iff ρ T hs P X z).mp hz]
    exact (h X).1
  rw [ribbon_iff,(h X).2 e]

theorem IntegralOnSphere.embeddings (h : IntegralOnSphere ρ T hs P)
    {C : Type} [Finite C] {L : SphereLink C} (F : SphereFraming L) (color : C → A) :
    (∃! z, SphericalLinks.HasValue ρ T hs F color P z) ∧
    (∀ z, SphericalLinks.HasValue ρ T hs F color P z → 0 ≤ localValue p z) ∧
    (IsEmpty C → ∀ z, SphericalLinks.HasValue ρ T hs F color P z ↔ z = 1) := by
  refine ⟨value_unique ρ T hs P F color,fun z hz => ?_,fun _ z => ?_⟩
  · rw [(value_iff ρ T hs P F color z).mp hz]
    exact (h _).1
  rw [value_iff,(h _).2 (by simp [count_class])]

theorem value_integral {C : Type} {N : C → ℕ} (P : ∀ c, J →ₐ[PadicAlgCl p]
      Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)) (h : BraidValueIntegral p ρ T) :
    (∀ L : FramedLink C, 0 ≤ localValue p (L.value P T hs ρ)) ∧
      (FramedLink.none C).value P T hs ρ = 1 := by
  exact IntegralOnSphere.diagrams hs P (sphere_integral hs P h)

end LeanK6.Divisibility.ClosedBraids
end
