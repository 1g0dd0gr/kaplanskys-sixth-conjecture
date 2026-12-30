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
public import LeanK6.InvariantTensors.StructureConstants.MarkedPointDimension
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
The coordinate functions on the marked stabilizer form the reduced quotient by the
inverse-matrix and stabilizer equations at the given point.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure LeanK6.Fusion MvPolynomial
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

def markedEquations (y : D.Entry F → k) : Ideal (MvPolynomial (GaugeIndex F.n) k) :=
  Ideal.span (Set.range (equation (K := k) F.n) ∪
    Set.range (fun i => orbitPolynomial F.n D.src D.tgt y i - C (y i)))

theorem marked_zeroLocus (y : D.Entry F → k) :
    zeroLocus k (D.markedEquations F y) =
      {g | IsGauge F.n g ∧ transformed F.n D.src D.tgt y g = y} := by
  classical
  rw [markedEquations,zeroLocus_span]
  ext g
  change (∀ P ∈ _, aeval g P = 0) ↔ _
  have val (i : D.Entry F) :
      aeval g (orbitPolynomial F.n D.src D.tgt y i) = transformed F.n D.src D.tgt y g i :=
    orbit_eval F.n D.src D.tgt (RingHom.id k) y g i
  constructor
  · intro h
    refine ⟨(gauge_iff F.n (RingHom.id k) g).mpr (fun j => h _ (Or.inl ⟨j,rfl⟩)),?_⟩
    funext i
    have e := h _ (Or.inr ⟨i,rfl⟩)
    simpa only [map_sub,aeval_C,Algebra.algebraMap_self_apply,val,sub_eq_zero] using e
  · rintro ⟨hg,hy⟩ P (⟨j,rfl⟩|⟨i,rfl⟩)
    · exact (gauge_iff F.n (RingHom.id k) g).mp hg j
    · simp only [map_sub,val,hy,aeval_C,Algebra.algebraMap_self_apply,sub_self]

def markedEval (y : D.Entry F → k) :
    MvPolynomial (GaugeIndex F.n) k →ₐ[k] (D.FixedMarked F y → k) :=
  aeval (R := k) (fun j (g : D.FixedMarked F y) => g.val j)

theorem markedEval_image (y : D.Entry F → k) :
    D.markedCoordinates F y = (D.markedEval F y).range :=
  Algebra.adjoin_range_eq_range_aeval k (fun j (g : D.FixedMarked F y) => g.val j)

theorem markedEval_at (y : D.Entry F → k) (g : D.FixedMarked F y)
    (P : MvPolynomial (GaugeIndex F.n) k) : D.markedEval F y P g = aeval g.val P := by
  let ev := Pi.evalAlgHom k (fun _ : D.FixedMarked F y => k) g
  have hh : ev.comp (D.markedEval F y) = aeval g.val := MvPolynomial.algHom_ext fun i => by
    simp only [AlgHom.comp_apply,markedEval,aeval_X]
    rfl
  exact AlgHom.congr_fun hh P

theorem markedEval_vanishing (y : D.Entry F → k) :
    RingHom.ker (D.markedEval F y).rangeRestrict.toRingHom =
      vanishingIdeal k {g | IsGauge F.n g ∧ transformed F.n D.src D.tgt y g = y} := by
  apply Ideal.ext
  intro P
  change (D.markedEval F y).rangeRestrict P = 0 ↔ ∀ g, _ → aeval g P = 0
  constructor
  · intro h g hg
    exact (D.markedEval_at F y ⟨g,hg⟩ P).symm.trans
      (congrFun (congrArg (fun u : (D.markedEval F y).range => u.val) h) ⟨g,hg⟩)
  · intro h
    apply Subtype.ext
    funext g
    exact (D.markedEval_at F y g P).trans (h g.val g.property)

theorem markedEval_radical [IsAlgClosed k] (y : D.Entry F → k) :
    RingHom.ker (D.markedEval F y).rangeRestrict.toRingHom = (D.markedEquations F y).radical :=
  (D.markedEval_vanishing F y).trans <| (congrArg (vanishingIdeal k)
    (D.marked_zeroLocus F y).symm).trans (vanishingIdeal_zeroLocus_eq_radical (K := k) (D.markedEquations F y))

noncomputable def reducedMarkedEquiv [IsAlgClosed k] (y : D.Entry F → k) :
    (MvPolynomial (GaugeIndex F.n) k ⧸ (D.markedEquations F y).radical) ≃ₐ[k]
      D.markedCoordinates F y :=
  by
    let e := D.markedEval F y
    let f : MvPolynomial (GaugeIndex F.n) k →ₐ[k] e.range := e.rangeRestrict
    let Q := MvPolynomial (GaugeIndex F.n) k
    let d₁ : (Q ⧸ (D.markedEquations F y).radical) ≃ₐ[k] Q ⧸ RingHom.ker f.toRingHom :=
      Ideal.quotientEquivAlgOfEq k (D.markedEval_radical F y).symm
    let d₂ : (Q ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] e.range :=
      Ideal.quotientKerAlgEquivOfSurjective (f := f) e.rangeRestrict_surjective
    let d₃ : e.range ≃ₐ[k] D.markedCoordinates F y :=
      Subalgebra.equivOfEq e.range (D.markedCoordinates F y) (D.markedEval_image F y).symm
    exact (d₁.trans d₂).trans d₃

theorem reduced_marked_stabilizer_dimension [IsAlgClosed k] [CharZero k]
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    ringKrullDim (MvPolynomial (GaugeIndex F.n) k ⧸ (D.markedEquations F y).radical) =
      ringKrullDim (D.scalarCoordinatesOverField (k := k)) :=
  (ringKrullDim_eq_of_ringEquiv (D.reducedMarkedEquiv F y).toRingEquiv).trans
    (D.marked_stabilizer_point_dimension F T x ht hc y hy)
end LeanK6.Structure.Shape
