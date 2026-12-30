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

public import LeanK6.LinkInvariants.RibbonTangles.Standard
public import LeanK6.LinkInvariants.RibbonTangles.Structural
public import LeanK6.LinkInvariants.RibbonTangles.Closing
public import LeanK6.LinkInvariants.RibbonTangles.Closures
public import LeanK6.ColoredSpheres.RibbonOperators.DoubleBraidingEquivalence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Integral complete contractions for the center (§5.2)
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.ColoredSpheres.Braid LeanK6.TraceBounds.AntipodeTrace Module

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5200

section Double

variable {K H ι α : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    [Fintype α] [DecidableEq α] (c : Basis α K (Presented t (read b)))

include hb in
theorem double_dimension :
    finrank K (Presented t (read b)) = (Fintype.card ι)^2 := by
  apply le_antisymm _ (pbw_core b hb)
  rw [pow_two,← Fintype.card_prod]
  exact finrank_le_of_span_eq_top (v := (universal t (read b)).mon) (span_top hb)

include b in
theorem dimension_ne_zero : Fintype.card ι ≠ 0 := by
  have h : (1 : H) ≠ 0 := by
    intro e
    have he := congrArg (Bialgebra.counitAlgHom K H) e
    rw [map_one,map_zero] at he
    exact one_ne_zero he
  letI : Nontrivial H := ⟨1,0,h⟩
  letI : Module.Finite K H := Module.Finite.of_basis b
  rw [← finrank_eq_card_basis b]
  exact (Module.finrank_pos (R := K) (M := H)).ne'

end Double

section Realized

variable {p : ℕ} [Fact p.Prime]
    {H ι J : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι (PadicAlgCl p) H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    [Ring J] [HopfAlgebra (PadicAlgCl p) J] [Module.Finite (PadicAlgCl p) J]
    [IsSemisimpleRing J] (r : Realization t (read b) J)
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    {F : Type*} [Field F] (f : AlgebraicClosure ℚ →+* F)
    {I O : Type*} {C : I → Color b hb} {s z : O → List I}
    {a : Coefficient (fun i => (C i).d) s z → PadicAlgCl p}

/-- The contraction argument is independent of the presentation of the
double. The two actions and the crossing are fixed by the realization. -/
theorem diagrams_of_realization (links : BraidLinks f ρ r.T)
    (dim : finrank (PadicAlgCl p) J = (Fintype.card ι)^2)
    (onto : Function.Surjective r.T.drinfeld)
    (h : System hs (Fintype.card ι) C s z a) :
    Diagrams (fun i => (C i).d) s z p a := by
  obtain ⟨L⟩ := exists_integral (K := PadicAlgCl p) (H := J)
  obtain ⟨R⟩ := LinkedPair.row ρ r.T r.invol L dim onto
  have hV := h.vertices (r.structural (hb := hb) ρ L hs (Fintype.card ι))
  exact hV.diagrams (Pack.calculus (r.cable (hb := hb) ρ L) R (BraidLinks.closures f ρ r.T links))
    (dimension_ne_zero b) (link_integral f p)

end Realized

section Complete

variable {p : ℕ} [Fact p.Prime]
    {H ι α : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι (PadicAlgCl p) H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    [Fintype α] [DecidableEq α] (c : Basis α (PadicAlgCl p) (Presented t (read b)))
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (ρ : Presented t (read b) ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    {F : Type*} [Field F] (f : AlgebraicClosure ℚ →+* F)
    {I O : Type*} {C : I → Color b hb} {s z : O → List I}
    {a : Coefficient (fun i => (C i).d) s z → PadicAlgCl p}

/-- Integral diagrams for arbitrary simultaneous port permutations. The only link input
concerns closed braids in the split double. -/
theorem diagrams
    (links : letI := DoubleOperations.hopf b hb hs c
             BraidLinks f ρ (BuildDouble.Rmatrix b hb hs c))
    (h : System hs (Fintype.card ι) C s z a) :
    Diagrams (fun i => (C i).d) s z p a := by
  letI := DoubleOperations.hopf b hb hs c
  letI : Module.Finite (PadicAlgCl p) (Presented t (read b)) := finite_presented hb
  letI : IsSemisimpleRing (Presented t (read b)) := DoubleOperations.semisimple b hb hs
  exact diagrams_of_realization b hb hs (standard b hb hs c) ρ f links (double_dimension b hb)
    (BuildDouble.Rmatrix_bijective b hb hs c).surjective h

end Complete
end LeanK6.Ribbon
