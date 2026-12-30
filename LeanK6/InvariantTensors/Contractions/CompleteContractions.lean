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

public import LeanK6.LinkInvariants.IntegralLinkValues
public import LeanK6.InvariantTensors.Contractions.SpanningTree
public import LeanK6.InvariantTensors.Contractions.Matchings
public import LeanK6.InvariantTensors.Contractions.Square
public import LeanK6.InvariantTensors.Contractions.Unary
public import LeanK6.InvariantTensors.Contractions.Transport

@[expose] public section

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
open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.TraceBounds LeanK6.TraceBounds.AntipodeTrace
open BuildDouble BuildDouble.OrdinaryChange LeanK6.IntegralTensors
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open SphericalChart LocalSystems.Common Padding LeanK6.AllWords LeanK6.Ribbon LeanK6.TracePairing
open LeanK6.IntegralTensors.RegularMeridian.BraidClosure LeanK6.Exhaust LeanK6.IntegralTensors.Orbit

local notation "Q̄" => AlgebraicClosure ℚ

open ColoredDisk ColoredDisk.FramedLifts LeanK6.Statements

/-- The part of (5.1) needed after expansion, with the simple labels of
the prescribed splitting. The objects are closed oriented diagrams. -/
def SimpleValues {p : ℕ} [Fact p.Prime] {J : Type} [Ring J]
    [HopfAlgebra (PadicAlgCl p) J] {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
    (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) c) (T : Crossing (PadicAlgCl p) J)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))) : Prop :=
  ∀ L : Links.FramedLink (Fin m), 0 ≤ localValue p (L.value (Closure.atoms ρ) T hs ρ)

def RepresentativeValues {p : ℕ} [Fact p.Prime] {J : Type} [Ring J]
    [HopfAlgebra (PadicAlgCl p) J] {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
    (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) c) (T : Crossing (PadicAlgCl p) J)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))) : Prop :=
  ∀ L : Links.FramedLink (TensorContractions.Representatives ρ),
    0 ≤ localValue p (L.value (TensorContractions.coloring ρ Subtype.val) T hs ρ)

section LinkValues
variable {p : ℕ} [Fact p.Prime] {J : Type} [Ring J]
    [HopfAlgebra (PadicAlgCl p) J] {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
    {ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) c} {T : Crossing (PadicAlgCl p) J}
    {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := J))}

theorem SimpleValues.representatives (h : SimpleValues ρ T hs) : RepresentativeValues ρ T hs := by
  intro L
  obtain ⟨M,e⟩ := TensorContractions.forget_representatives ρ T hs L
  rw [e]
  exact h M

/-- Every trace needed by the meridian calculus is the value of an
explicitly closed colored tangle. -/
theorem RepresentativeValues.closures (values : RepresentativeValues ρ T hs) :
    Closures ρ T (AtLeast (finiteValue p) 0) where
  zero := Or.inl rfl
  add := fun hx hy => finiteValue_nonarch p 0 _ _ hx hy
  closed w f hf := by
    obtain ⟨L,hL⟩ := Closure.trace_diagram ρ T hs w f hf
    obtain ⟨M,hM⟩ := TensorContractions.link_on_representatives ρ T hs L
    rw [← hL, hM]
    exact (IntegralTensors.local_iff p _).mp (values M)

theorem SimpleValues.closures (values : SimpleValues ρ T hs) :
    Closures ρ T (AtLeast (finiteValue p) 0) := values.representatives.closures

end LinkValues

section Contractions
variable {p : ℕ} [Fact p.Prime] {A ι : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (a : Basis ι (PadicAlgCl p) A) (ha : Fits a t)
  (sa : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]

/-- Complete contractions with the full list of operations in §5.1.
This includes the two directions of the left and right Hom adjunctions
as separate one-input vertices, in addition to the basic generators. -/
def TensorContractions.CompleteContractions (N : ℕ) : Prop :=
  ∀ {I O : Type} [Fintype I] [Fintype O] (C : I → Color a ha) (s z : O → List I)
    (c : Coefficient (fun i => (C i).d) s z → PadicAlgCl p),
    TensorContractions.Operations sa N C s z c → Diagrams (fun i => (C i).d) s z p c

/-- Restrict the structural operations to the generators used for the finite bases. -/
theorem TensorContractions.CompleteContractions.toBasic {N : ℕ}
    (h : TensorContractions.CompleteContractions a ha sa N) :
    AllContractions (b := a) (hb := ha) sa N := by
  intro I O _ _ C s z c hc
  exact h C s z c (fun i => .basic (hc i))

theorem complete_contractions_of_representatives {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    [Module.Finite (PadicAlgCl p) J] [IsSemisimpleRing J] {x : Slot ι → PadicAlgCl p}
    (r : Realization t x J) (he : x = read a) (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (h : RepresentativeValues ρ r.T r.invol) (dim : finrank (PadicAlgCl p) J = (Fintype.card ι)^2)
    (onto : Function.Surjective r.T.drinfeld) :
    TensorContractions.CompleteContractions a ha sa (Fintype.card ι) := by
  subst x
  obtain ⟨L⟩ := exists_integral (K := PadicAlgCl p) (H := J)
  -- Take row zero of the full unnormalized Hopf-link square.
  obtain ⟨R⟩ := TensorContractions.row ρ r.T r.invol L dim onto
  -- Each residual projector is expanded by meridians. Lemma 5.1 applies
  -- to every closed diagram resulting from the expansion.
  have hclose : Closures ρ r.T (AtLeast (finiteValue p) 0) := h.closures
  let κ := Pack.calculus (r.cable (hb := ha) ρ L) R hclose
  intro I O _ _ C s z c hc
  -- Realize the vertices and keep N² on each two-output occurrence.
  have hV := TensorContractions.Operations.vertices r ρ L hc
  -- Spanning trees, (5.3), cyclic closure at a nonseparating cut,
  -- and Vandermonde inversion for the nonzero eigenvalues.
  exact TensorContractions.diagrams hV κ (dimension_ne_zero a) (fun _ hx => hx)

/-- **Lemma 5.2 from Lemma 5.1** for the given splitting of the double.
An arbitrary finite list of tensors, including Hom bends, may be wired up
using each port once. -/
theorem complete_contractions_of_links {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    [Module.Finite (PadicAlgCl p) J] [IsSemisimpleRing J] {x : Slot ι → PadicAlgCl p}
    (r : Realization t x J) (he : x = read a) (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (h : SimpleValues ρ r.T r.invol) (dim : finrank (PadicAlgCl p) J = (Fintype.card ι)^2)
    (onto : Function.Surjective r.T.drinfeld) :
    TensorContractions.CompleteContractions a ha sa (Fintype.card ι) :=
  complete_contractions_of_representatives a ha sa r he ρ h.representatives dim onto

/-- Restriction to the generators used to construct the lattices in §5. -/
theorem contractions_of_links {J : Type} [Ring J] [HopfAlgebra (PadicAlgCl p) J]
    [Module.Finite (PadicAlgCl p) J] [IsSemisimpleRing J] {x : Slot ι → PadicAlgCl p}
    (r : Realization t x J) (he : x = read a) (ρ : J ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (h : SimpleValues ρ r.T r.invol) (dim : finrank (PadicAlgCl p) J = (Fintype.card ι)^2)
    (onto : Function.Surjective r.T.drinfeld) :
    AllContractions (b := a) (hb := ha) sa (Fintype.card ι) := by
  exact TensorContractions.CompleteContractions.toBasic a ha sa
    (complete_contractions_of_links a ha sa r he ρ h dim onto)

/-- The same for the double of an algebra U with the structure coefficients of A. -/
theorem complete_contractions_of_splitting {U : Type} [Ring U] [HopfAlgebra (PadicAlgCl p) U]
    (u : Basis ι (PadicAlgCl p) U) (hu : Fits u t)
    (su : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := U)))
    (he : read u = read a) (ρ : Presented t (read u) ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (h : letI := DoubleOperations.hopf u hu su (splitBasis ρ)
         SimpleValues ρ (Rmatrix u hu su (splitBasis ρ)) (DoubleOperations.square u hu su (splitBasis ρ))) :
    TensorContractions.CompleteContractions a ha sa (Fintype.card ι) := by
  let := DoubleOperations.hopf u hu su (splitBasis ρ)
  have : Module.Finite (PadicAlgCl p) (Presented t (read u)) := finite_presented hu
  have : IsSemisimpleRing (Presented t (read u)) := DoubleOperations.semisimple u hu su
  let r := standard u hu su (splitBasis ρ)
  intro I O _ _ C s z x hx
  exact complete_contractions_of_links a ha sa r he ρ h
    (double_dimension u hu) (Rmatrix_bijective u hu su (splitBasis ρ)).surjective C s z x hx

theorem contractions_of_splitting {U : Type} [Ring U] [HopfAlgebra (PadicAlgCl p) U]
    (u : Basis ι (PadicAlgCl p) U) (hu : Fits u t)
    (su : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := U)))
    (he : read u = read a) (ρ : Presented t (read u) ≃ₐ[PadicAlgCl p] SplitAlg (PadicAlgCl p) d)
    (h : letI := DoubleOperations.hopf u hu su (splitBasis ρ)
         SimpleValues ρ (Rmatrix u hu su (splitBasis ρ)) (DoubleOperations.square u hu su (splitBasis ρ))) :
    AllContractions (b := a) (hb := ha) sa (Fintype.card ι) :=
  TensorContractions.CompleteContractions.toBasic a ha sa
    (complete_contractions_of_splitting a ha sa u hu su he ρ h)
end Contractions

variable {H : Type} [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d))
  {m : ℕ} {c : Fin m → ℕ} [∀ i, NeZero (c i)]
  (e : Presented (matrixTable d) (read a) ≃ₐ[Q̄] SplitAlg Q̄ c)

include ha in
/-- Lemma 5.2 for every Hopf algebra A over the algebraic closure of ℚ_p with the
structure coefficients of the extension of H. -/
theorem complete_table_of_links (p : ℕ) [Fact p.Prime] (input : IntegralLinks) {A : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
    (b : Basis (BlockIx d) (PadicAlgCl p) A) (hb : Fits b (matrixTable d))
    (sb : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
    (hab : read b = localEmbedding p ∘ read a) :
    TensorContractions.CompleteContractions b hb sb (Fintype.card (BlockIx d)) := by
  have sa := antipode_involutive (K := Q̄) (H := H)
  obtain ⟨m, c, hc, e, -, -⟩ := Block.split.{0} a ha sa
  have values := input H n d a ha m c e p (C := Fin m)
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=PadicAlgCl p) a ha
  let := DoubleOperations.hopf (inputBasis (K:=PadicAlgCl p) a) (input_fits a ha) (input_involutive a ha sa)
    (splitBasis (specializedSplit (K:=PadicAlgCl p) a ha e))
  intro I O _ _ C s z x hx
  exact complete_contractions_of_splitting b hb sb (inputBasis (K:=PadicAlgCl p) a)
    (input_fits (K:=PadicAlgCl p) a ha) (input_involutive (K:=PadicAlgCl p) a ha sa)
    ((input_read (K:=PadicAlgCl p) a ha).trans hab.symm) (specializedSplit (K:=PadicAlgCl p) a ha e)
    (ClosedBraids.IntegralOnSphere.diagrams _ _
      (ObjectColors.in_matrices _ (Closure.atoms (specializedSplit (K:=PadicAlgCl p) a ha e))
        (values (ObjectColors.objects (Closure.atoms
          (specializedSplit (K:=PadicAlgCl p) a ha e)))))).1 C s z x hx

include ha in
theorem table_of_links (p : ℕ) [Fact p.Prime] (input : IntegralLinks) {A : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
    (b : Basis (BlockIx d) (PadicAlgCl p) A) (hb : Fits b (matrixTable d))
    (sb : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
    (hab : read b = localEmbedding p ∘ read a) :
    AllContractions (b := b) (hb := hb) sb (Fintype.card (BlockIx d)) :=
  TensorContractions.CompleteContractions.toBasic b hb sb (complete_table_of_links a ha p input b hb sb hab)

/-- **Lemma 5.2.** Every complete contraction of copies of the structural tensors
of K = Rep D(H), of the trace pairing P and of N² P⁻¹, N = dim H, is integral at ν. -/
theorem complete_contractions_of_link_values (p : ℕ) [Fact p.Prime] (input : IntegralLinks) :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    TensorContractions.CompleteContractions (inputBasis (K:=PadicAlgCl p) a)
      (input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H) := by
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=PadicAlgCl p) a ha
  rw [finrank_eq_card_basis a]
  intro I O _ _ C s z x hx
  exact complete_table_of_links a ha p input _ _ _ (input_read (K:=PadicAlgCl p) a ha) C s z x hx

theorem contractions_of_link_values (p : ℕ) [Fact p.Prime] (input : IntegralLinks) :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    AllContractions (b := inputBasis (K:=PadicAlgCl p) a)
      (hb := input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H) := by
  let : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
  let := inputHopf (K:=PadicAlgCl p) a ha
  intro I O _ _ C s z x hx
  exact TensorContractions.CompleteContractions.toBasic _ _ _ (complete_contractions_of_link_values a ha p input) C s z x hx

/-- Lemma 5.2. Complete contractions of any finite system of structural
tensors on the double are integral at every prime. -/
def IntegralContractions : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra Q̄ H] [FiniteDimensional Q̄ H] [IsSemisimpleRing H]
    (n : ℕ) (d : Fin n → ℕ) [∀ i, NeZero (d i)]
    (a : Basis (BlockIx d) Q̄ H) (ha : Fits a (matrixTable d)) (p : ℕ) [Fact p.Prime],
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    AllContractions (b := inputBasis (K:=PadicAlgCl p) a)
      (hb := input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H)

/-- Lemma 5.1 → Lemma 5.2. -/
theorem Argument.contractions (links : IntegralLinks) : IntegralContractions := by
  intro H _ _ _ _ n d _ a ha p _
  exact contractions_of_link_values a ha p links

include ha in
/-- Lemma 5.2 over another presentation of the same Hopf table, starting at §4.6. -/
theorem lemma_5_2_table (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) {A : Type} [Ring A] [HopfAlgebra (PadicAlgCl p) A]
    (b : Basis (BlockIx d) (PadicAlgCl p) A) (hb : Fits b (matrixTable d))
    (sb : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := A)))
    (hab : read b = localEmbedding p ∘ read a) :
    AllContractions (b := b) (hb := hb) sb (Fintype.card (BlockIx d)) := by
  have spectrum : OnDoubles UnitSpectrum := @proposition_4_6 input
  intro I O _ _ C s z x hx
  exact table_of_links a ha p (Argument.links spectrum) b hb sb hab C s z x hx

/-- **Lemma 5.2.** Every complete contraction of copies of the structural tensors
of K = Rep D(H), of the trace pairing P and of N² P⁻¹, N = dim H, is integral at ν. -/
theorem lemma_5_2 (p : ℕ) [Fact p.Prime] (input : OnDoubles OnSphere) :
    letI : Algebra Q̄ (PadicAlgCl p) := (localEmbedding p).toAlgebra
    letI := inputHopf (K:=PadicAlgCl p) a ha
    AllContractions (b := inputBasis (K:=PadicAlgCl p) a)
      (hb := input_fits (K:=PadicAlgCl p) a ha)
      (input_involutive (K:=PadicAlgCl p) a ha (antipode_involutive (K := Q̄) (H := H)))
      (finrank Q̄ H) := by
  have spectrum : OnDoubles UnitSpectrum := @proposition_4_6 input
  intro I O _ _ C s z x hx
  exact contractions_of_link_values a ha p (Argument.links spectrum) C s z x hx

end LeanK6.Divisibility
