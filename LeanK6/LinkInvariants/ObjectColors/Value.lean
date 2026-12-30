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

public import LeanK6.LinkInvariants.ObjectColors.Coordinates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ObjectColors
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon LeanK6.Statements LeanK6.Statements.Links
open SphericalLinks Colors Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 7600
set_option synthInstance.maxHeartbeats 200000
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {A : Type} {N M : A → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K d} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    {Q : ∀ i, J →ₐ[K] Matrix (Fin (M i)) (Fin (M i)) K}


variable [CharZero K] [∀ i, NeZero (d i)] (ρ : J ≃ₐ[K] SplitAlg K d)
    (T : Crossing K J) (hs : Function.Involutive (HopfAlgebra.antipode K (A:=J)))
    (U : A → Label K J) (X : Class A)

def HasValue (z : K) : Prop :=
  ∃ b : Coordinates U, RibbonValue ρ T hs b.coefficients X z

def value : K := evaluate ρ T hs (standard U).coefficients X

theorem by_basis (b : Coordinates U) : value ρ T hs U X = evaluate ρ T hs b.coefficients X :=
  change_values T hs ρ (fun i =>
    intertwiner ((standard U).basis i) (b.basis i) (identity (U i))) X

theorem isomorphic (V : A → Label K J) (e : ∀ i, Isomorphism (U i) (V i)) :
    value ρ T hs U X = value ρ T hs V X :=
  change_values T hs ρ (fun i =>
    intertwiner ((standard U).basis i) ((standard V).basis i) (e i)) X

theorem equivalent (z : K) : HasValue ρ T hs U X z ↔ z = value ρ T hs U X := by
  constructor
  · rintro ⟨b,u⟩
    exact ((ribbon_iff _ _ _ _ _ _).mp u).trans (by_basis ρ T hs U X b).symm
  · intro e
    exact ⟨standard U,(ribbon_iff _ _ _ _ _ _).mpr e⟩

theorem all_coordinates (z : K) :
    HasValue ρ T hs U X z ↔ ∀ b : Coordinates U, RibbonValue ρ T hs b.coefficients X z := by
  refine ⟨fun a b => ?_,fun h => ⟨standard U,h _⟩⟩
  rw [ribbon_iff,← by_basis]
  exact (equivalent ρ T hs U X z).mp a

theorem unique : ∃! z, HasValue ρ T hs U X z :=
  ⟨_,(equivalent ρ T hs U X _).mpr rfl,fun z => (equivalent ρ T hs U X z).mp⟩

theorem matrix_value (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K) :
    value ρ T hs (objects P) X = evaluate ρ T hs P X := by
  rw [by_basis _ _ _ _ _ (given P)]
  change evaluate ρ T hs (N:=N) (given P).coefficients X = _
  rw [coefficients_given]

theorem matrix_iff (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K) (z : K) :
    HasValue ρ T hs (objects P) X z ↔ RibbonValue ρ T hs P X z := by
  rw [equivalent,matrix_value,ribbon_iff]

variable {C : Type} [_root_.Finite C] {L : LinkApprox.SphereLink C}
    (F : LinkApprox.SphereFraming L) (color : C → A)

theorem embedding_iff (z : K) :
    HasValue ρ T hs U (classOf F color) z ↔
      ∀ b : Coordinates U, SphericalLinks.HasValue ρ T hs F color b.coefficients z := by
  rw [all_coordinates]
  exact forall_congr' fun b => (ribbon_iff _ _ _ _ _ _).trans (value_iff _ _ _ _ _ _ _).symm

end LeanK6.Divisibility.ObjectColors
end

