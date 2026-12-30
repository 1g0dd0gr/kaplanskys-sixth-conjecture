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
public import LeanK6.InvariantTensors.IntegralOrbits.LatticeExistence
public import LeanK6.InvariantTensors.Contractions.CompleteContractions
public import LeanK6.InvariantTensors.IntegralBases
public import LeanK6.Divisibility.DiagonalObject.RDGoal

@[expose] public section
/-!
§5.2–5.3. Build the finite systems of Lemma 5.4 by using 5.2 and 5.3
on the same algebraic table. Keep the equality with the coefficients in the
field of ultralimits, as required by the application to any prime in §7.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace LeanK6.Ultra LeanK6.Exhaust
open LeanK6.ColoredSpheres.Braid
open BuildDouble BuildDouble.OrdinaryChange LeanK6.Simple

local notation "Q̄" => AlgebraicClosure ℚ

open LeanK6.IntegralTensors.Orbit

/-- The finite systems to which Lemma 5.3 is applied. A single tuple of
bases is required for all the tensors in the chosen system. -/
def IntegralBases : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [Fact p.Prime] (a : Coefficient d s t → PadicAlgCl p),
    Diagrams d s t p a → ∃ g : GaugeIndex d → PadicAlgCl p,
      IsGauge d g ∧ ∀ i, transformed d s t a g i ∈ integers p

/-- Lemma 5.3, after descending a finite tuple to a finite coefficient
field and extending the resulting lattices to the algebraic closure. -/
theorem Argument.bases : IntegralBases := by
  intro I J _ _ d s t p _ a h
  exact finite_gauge d s t p a h

/-- After adjoining the finitely many coordinates of a system over the
algebraic closure of ℚₚ, Lemma 5.3 gives the bases used in Lemma 5.4. -/
theorem finite_bases (bases : IntegralBases) {p : ℕ} [Fact p.Prime] {J ι : Type}
    [Ring J] [HopfAlgebra (PadicAlgCl p) J] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {a : Basis ι (PadicAlgCl p) J} {ha : Fits a t}
    {hsa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))}
    {N : ℕ} {S : Type} (Λ : S → Letter.{0} t (read a))
    (h : AllContractions (b := a) (hb := ha) hsa N) :
    Statements.FiniteBases (ha := ha) hsa N Λ := by
  intro A E _ _ L _ s r x system
  exact bases (fun i => (L i).d) s r p x (h L s r x system)

/-- The input to §§6–7, obtained from the conclusion of Lemma 5.4. -/
theorem Argument.simultaneous (contractions : IntegralContractions) (bases : IntegralBases)
    {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
    (hsb : Function.Involutive (HopfAlgebra.antipode (Local p) (A:=H))) (N : ℕ)
    (hn : N = Fintype.card (BlockIx d))
    (hg : ∃ x : Slot (BlockIx d) → Q̄,
      Valid (matrixTable d) x ∧ read b = scalarEmbedding p ∘ x) :
    ∃ r : SimpleWords.NormFamily b hb, SimpleWords.Structural hsb N r := by
  obtain ⟨y,hy,hyb⟩ := hg
  let A := SplitAlg Q̄ d
  let idA : A ≃ₐ[Q̄] SplitAlg Q̄ d := AlgEquiv.refl
  let a₀ := splitBasis idA
  let ha₀ := split_fits idA
  let := hopfOfTable a₀ (matrixTable d) y ha₀ hy
  have h₀ : read a₀ = y := read_rebuild a₀ ha₀ y hy
  have : FiniteDimensional Q̄ A := Module.Finite.of_basis a₀
  have : IsSemisimpleRing A := semisimple_of_split idA
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=PadicAlgCl p) a₀ ha₀
  let a := inputBasis (K:=PadicAlgCl p) a₀
  let ha := input_fits (K:=PadicAlgCl p) a₀ ha₀
  let hsa := input_involutive (K:=PadicAlgCl p) a₀ ha₀ (antipode_involutive (K:=Q̄) (H:=A))
  have h : base (PadicAlgCl p) ∘ read a = read b := by
    rw [input_read (K:=PadicAlgCl p) a₀ ha₀,h₀,hyb]
    rfl
  have hn' : N = finrank Q̄ A := hn.trans (finrank_eq_card_basis a₀).symm
  have nz : N ≠ 0 := by
    rw [hn]
    exact Ribbon.dimension_ne_zero a₀
  have ints : AllContractions (b:=a) (hb:=ha) hsa N := by
    rw [hn']
    exact contractions A n d a₀ ha₀ p
  obtain ⟨m,Λ,i,hΛ,hi⟩ := central_simples a ha hsa
  obtain ⟨_,_,_,_,_,hr⟩ :=
    Statements.lemma_5_4_of_elementary a ha hsa b hb hsb h N nz Λ hΛ i hi
      (Statements.FiniteBases.elementary (finite_bases bases Λ ints))
  exact hr

theorem Argument.norms (contractions : IntegralContractions) (bases : IntegralBases) :
    Stage.CostInput := by
  intro p hp n d hd H rh ah b hb hsb N hn hg
  obtain ⟨_,A⟩ := Argument.simultaneous contractions bases b hb hsb N hn hg
  exact ⟨A.central,A.ribbon⟩

/-- From the arithmetic step in §4.6 to the norms used in §§6–7. -/
theorem central_norms (source : OnDoubles OnSphere) : Stage.CostInput := by
  have links := Argument.links (@proposition_4_6 source)
  intro p hp n d hd H rh ah b hb hs N hn hg
  exact Argument.norms (Argument.contractions links) Argument.bases b hb hs N hn hg

end LeanK6.Divisibility
