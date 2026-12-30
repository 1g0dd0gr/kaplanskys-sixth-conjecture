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

public import LeanK6.LinkInvariants.ObjectColors.Value
public import LeanK6.LinkInvariants.Colorings.Integral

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


open LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit LeanK6.AllWords
open LeanK6.Exhaust LeanK6.TracePairing ClosedBraids

variable {p : ℕ} [Fact p.Prime] {D : Type} [Ring D] [HopfAlgebra (PadicAlgCl p) D]
    [∀ i, NeZero (d i)] (e : D ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (T : Crossing (PadicAlgCl p) D)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A:=D)))
    (U : A → Label (PadicAlgCl p) D)

def Integral : Prop :=
  ∀ X : Class A, (∃! z, HasValue e T hs U X z) ∧
    (∀ z, HasValue e T hs U X z → 0 ≤ localValue p z) ∧
    (count X = 0 → ∀ z, HasValue e T hs U X z ↔ z = 1)

variable {e T}

theorem of_coordinates (b : Coordinates U) (h : IntegralOnSphere e T hs b.coefficients) :
    Integral e T hs U := by
  intro X
  refine ⟨unique e T hs U X,fun z hz => ?_,fun k z => ?_⟩
  · exact (IntegralOnSphere.values hs b.coefficients h X).2.1 z
      ((all_coordinates e T hs U X z).mp hz b)
  rw [equivalent,by_basis _ _ _ _ _ b,(h X).2 k]

theorem of_artin (h : BraidValueIntegral p e T) : Integral e T hs U :=
  of_coordinates hs U (standard U) (sphere_integral hs _ h)

theorem in_matrices (P : ∀ i, D →ₐ[PadicAlgCl p] Matrix (Fin (N i)) (Fin (N i)) (PadicAlgCl p))
    (h : Integral e T hs (objects P)) : IntegralOnSphere e T hs P := by
  intro X
  have k := (matrix_iff e T hs X P _).mpr ((ribbon_iff e T hs P X _).mpr rfl)
  exact ⟨(h X).2.1 _ k,fun hz => ((h X).2.2 hz _).mp k⟩

theorem embeddings (h : Integral e T hs U)
    {C : Type} [_root_.Finite C] {L : LinkApprox.SphereLink C}
    (F : LinkApprox.SphereFraming L) (color : C → A) :
    (∃! z, ∀ b : Coordinates U, SphericalLinks.HasValue e T hs F color b.coefficients z) ∧
    (∀ b : Coordinates U, ∀ z, SphericalLinks.HasValue e T hs F color b.coefficients z →
        0 ≤ localValue p z) ∧
    (IsEmpty C → ∀ z, HasValue e T hs U (classOf F color) z ↔ z = 1) := by
  have k := h (classOf F color)
  refine ⟨?_,fun b z v => k.2.1 z ?_,fun _ => k.2.2 (by simp [count_class])⟩
  · simpa only [← embedding_iff] using k.1
  · exact ⟨b,v.of_class⟩

end LeanK6.Divisibility.ObjectColors
end

