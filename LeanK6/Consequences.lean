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
public import LeanK6.Main

@[expose] public section
noncomputable section
set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option maxRecDepth 7800
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Statements.Unconditional
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common FourFaces LeanK6.AllWords

open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit LeanK6.Ribbon LeanK6.Exhaust
open LeanK6.PeriodMaps.Sphere.LocalSystems
local notation "Q̄" => AlgebraicClosure ℚ

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c) (f : Q̄ →+* ℂ)

export LeanK6.Divisibility (theorem_4_5)

theorem proposition_4_6 :
    letI : Algebra Q̄ ℂ := f.toAlgebra
    letI := inputHopf (K:=ℂ) a ha
    let b := inputBasis (K:=ℂ) a
    let hb := input_fits (K:=ℂ) a ha
    let sb := input_involutive (K:=ℂ) a ha (antipode_involutive (K := Q̄) (H := H))
    let ec := specializedSplit (K:=ℂ) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ec)
    let T := Rmatrix b hb sb (splitBasis ec)
    let hs := DoubleOperations.square b hb sb (splitBasis ec)
    ∀ (p : List (Fin m)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
      (g : FramedMotion.SmoothTangentClasses p) (z : ℂ),
      Module.End.HasEigenvalue (mappingLinear ec T hs p h y g) z →
        z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  exact Divisibility.proposition_4_6 SphereIntegrality.on_sphere a ha e f

theorem lemma_5_1 (p : ℕ) [Fact p.Prime] :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    ∀ (w : List (Fin m)) (β : (word ep w).X ≃ₗ[PadicAlgCl p] (word ep w).X),
      Moves ep Tp (p:=w) (q:=w) β →
      ∀ (θ : PadicAlgCl p) (k : ℕ), 0 < k → θ ^ k = 1 →
        0 ≤ localValue p (θ * LinearMap.trace (PadicAlgCl p) _ β.toLinearMap) := by
  have values := Divisibility.closed_values a ha e p SphereIntegrality.on_sphere
  intro _ _ _ _ _ w β hβ θ k hk hθ
  exact (IntegralTensors.local_iff p _).mpr (values w β hβ θ k hk hθ)

theorem lemma_5_1_objects (p : ℕ) [Fact p.Prime] :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} (U : C → RibbonOperators.Label (PadicAlgCl p) (Presented (matrixTable d) (read b))),
      Divisibility.ObjectColors.Integral ep Tp hs U :=
  Divisibility.lemma_5_1_objects a ha e p SphereIntegrality.on_sphere

theorem lemma_5_1_links (p : ℕ) [Fact p.Prime] :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    let b := inputBasis (K:=PadicAlgCl p) a
    let hb := input_fits (K:=PadicAlgCl p) a ha
    let sb := input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H))
    let ep := specializedSplit (K:=PadicAlgCl p) a ha e
    letI := DoubleOperations.hopf b hb sb (splitBasis ep)
    let Tp := Rmatrix b hb sb (splitBasis ep)
    let hs := DoubleOperations.square b hb sb (splitBasis ep)
    ∀ {C : Type} {N : C → ℕ} (P : ∀ c, Presented (matrixTable d) (read b) →ₐ[PadicAlgCl p]
        Matrix (Fin (N c)) (Fin (N c)) (PadicAlgCl p)),
      (∀ L : Links.FramedLink C, 0 ≤ localValue p (L.value P Tp hs ep)) ∧
      (Links.FramedLink.none C).value P Tp hs ep = 1 := by
  exact Divisibility.lemma_5_1 a ha e p SphereIntegrality.on_sphere

include ha in
/-- The full list of structural operations for any realization of the local table. -/
theorem lemma_5_2_complete_table (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
    (b : Basis (BlockIx d) (PadicAlgCl p) A) (hb : Fits b (matrixTable d))
    (sb : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
    (hab : read b = localEmbedding p ∘ read a) :
    Divisibility.TensorContractions.CompleteContractions b hb sb (Fintype.card (BlockIx d)) := by
  intro I O _ _ C s z x hx
  exact Divisibility.complete_table_of_links a ha p
    (Divisibility.Argument.links (@Divisibility.proposition_4_6 SphereIntegrality.on_sphere)) b hb sb hab C s z x hx

/-- Lemma 5.2 including all four Hom adjunctions as one-input operations. -/
theorem lemma_5_2_complete (p : ℕ) [Fact p.Prime] :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    Divisibility.TensorContractions.CompleteContractions (inputBasis (K:=PadicAlgCl p) a)
      (input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H) := by
  intro I O _ _ C s z x hx
  exact Divisibility.complete_contractions_of_link_values a ha p
    (Divisibility.Argument.links (@Divisibility.proposition_4_6 SphereIntegrality.on_sphere)) C s z x hx

include ha in
theorem lemma_5_2_table (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
    (b : Basis (BlockIx d) (PadicAlgCl p) A) (hb : Fits b (matrixTable d))
    (sb : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
    (hab : read b = localEmbedding p ∘ read a) :
    AllContractions (b := b) (hb := hb) sb (Fintype.card (BlockIx d)) := by
  intro I O _ _ C s z x hx
  exact Divisibility.TensorContractions.CompleteContractions.toBasic b hb sb
    (lemma_5_2_complete_table a ha p b hb sb hab) C s z x hx

theorem lemma_5_2 (p : ℕ) [Fact p.Prime] :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    AllContractions (b := inputBasis (K:=PadicAlgCl p) a)
      (hb := input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H) := by
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=PadicAlgCl p) a ha
  intro I O _ _ C s z x hx
  exact Divisibility.TensorContractions.CompleteContractions.toBasic _ _ _ (lemma_5_2_complete a ha p) C s z x hx

export LeanK6.Divisibility (lemma_5_3)

end LeanK6.Statements.Unconditional
end
