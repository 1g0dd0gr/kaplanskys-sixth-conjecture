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
public import LeanK6.InvariantTensors.StructureConstants.MarkedRationalFibre
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Flat.Basic
/-!
The rational fibre and its geometric base change. Noether normalization uses the same
number of independent variables on both sides.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split Order
open scoped TensorProduct nonZeroDivisors
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

private theorem normalLiftChain {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (l : LTSeries (PrimeSpectrum A)) (p : PrimeSpectrum B)
    (hp : p.asIdeal.under A = l.head.asIdeal) :
    ∃ L : LTSeries (PrimeSpectrum B), L.length = l.length ∧ L.head = p := by
  induction l using RelSeries.inductionOn generalizing p with
  | singleton q => exact ⟨RelSeries.singleton _ p,rfl,rfl⟩
  | cons l q lt ih =>
    change p.asIdeal.under A = q.asIdeal at hp
    have hlt : q.asIdeal < l.head.asIdeal := lt
    obtain ⟨J,hJ,hprime,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      l.head.asIdeal p.asIdeal (hp ▸ hlt.le)
    let j : PrimeSpectrum B := ⟨J,hprime⟩
    have hj : p < j := by
      apply lt_of_le_of_ne hJ
      intro e
      exact hlt.ne (hp.symm.trans ((congrArg (Ideal.under A) e).trans hc))
    obtain ⟨L,hlen,hh⟩ := ih j hc
    refine ⟨L.cons p (by simpa [hh] using hj),by simpa using hlen,rfl⟩

private theorem normalIntegralDim {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · change (⨆ (l : LTSeries (PrimeSpectrum A)), (l.length : WithBot ℕ∞)) ≤ _
    apply iSup_le
    intro l
    have h : (⊥ : Ideal B).under A = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hinj
    obtain ⟨P,_,hP,hlo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal B)
      (h ▸ bot_le)
    obtain ⟨L,hl,_⟩ := normalLiftChain l (⟨P,hP⟩ : PrimeSpectrum B) hlo
    exact hl ▸ L.length_le_krullDim
  · apply krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (R := A) (I := p.asIdeal) (J := q.asIdeal) h


private theorem dim_finite_inj {P Q : Type} [CommRing P] [CommRing Q] (f : P →+* Q)
    (hf : Function.Injective f) (hfin : f.Finite) : ringKrullDim P = ringKrullDim Q := by
  letI := f.toAlgebra
  letI : Module.Finite P Q := hfin
  letI : Algebra.IsIntegral P Q := Algebra.IsIntegral.of_finite P Q
  exact normalIntegralDim hf

private theorem normalized_size (K E B : Type) [Field K] [Field E] [CommRing B] [IsDomain B]
    [Algebra K E] [Algebra K B] [Algebra.FiniteType K B] :
    ∃ n : ℕ, Algebra.trdeg K B = n ∧ ringKrullDim (E ⊗[K] B) = n := by
  obtain ⟨n,j,hj,hfin⟩ := exists_finite_inj_algHom_of_fg K B
  let P := MvPolynomial (Fin n) K
  have hdeg : Algebra.trdeg K B = n := by
    letI : Algebra P B := j.toRingHom.toAlgebra
    letI : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
    letI : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr hj
    letI : Module.Finite P B := hfin
    have h := trdeg_add_eq K P (A := B)
    have hz : Algebra.trdeg P B = 0 := trdeg_eq_zero
    rw [hz,add_zero] at h
    simpa [P] using h.symm
  let base := Algebra.TensorProduct.map (AlgHom.id K E) j
  have li : Function.Injective base := Module.Flat.lTensor_preserves_injective_linearMap (M := E) j.toLinearMap hj
  have lf : base.toRingHom.Finite := RingHom.Finite.tensorProductMap (f := AlgHom.id K E) (g := j) (RingHom.Finite.id E) hfin
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K E
  have hd := (dim_finite_inj base.toRingHom li lf).symm.trans (ringKrullDim_eq_of_ringEquiv e.toRingEquiv)
  exact ⟨n,hdeg,by simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field] using hd⟩

local instance normCoordDomain : IsDomain (Coord F.n k) := domain F.n k
local instance normModelDomain (w : D.Entry F → k) : IsDomain (model F.n D.src D.tgt k w) :=
  model_domain F.n D.src D.tgt k w

def tensorCancel (A K E G : Type) [CommRing A] [CommRing K] [CommRing E] [CommRing G]
    [Algebra A K] [Algebra K E] [Algebra A E] [Algebra A G]
    (heq : ∀ a : A, algebraMap A E a = algebraMap K E (algebraMap A K a)) :
    overTensorRing K E (overTensorRing A K G) ≃ₐ[E] overTensorRing A E G :=
  letI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq heq
  Algebra.TensorProduct.cancelBaseChange A K E E G

def actualGeometricCancel (w : D.Entry F → k) :
    letI := (D.genericOrbitFrac F w).toAlgebra
    overTensorRing (FractionRing (model F.n D.src D.tgt k w)) (GaugeOmega F k) (D.orbitRationalFibre F w)
      ≃ₐ[GaugeOmega F k] D.orbitTensorRing F w := by
  let A := model F.n D.src D.tgt k w
  let K := FractionRing A
  let E := GaugeOmega F k
  letI : Algebra K E := (D.genericOrbitFrac F w).toAlgebra
  letI : Algebra A E := (D.genericOrbitMap F w).toAlgebra
  exact tensorCancel A K E (Coord F.n k) (fun a => (D.genericOrbitFrac_restrict F w a).symm)

private theorem baseFiniteType (A K G : Type) [CommRing A] [CommRing K] [CommRing G]
    [Algebra A K] [Algebra A G] [Algebra.FiniteType A G] : Algebra.FiniteType K (overTensorRing A K G) := inferInstance

theorem orbitFibre_normalized_size (w : D.Entry F → k) : ∃ n : ℕ,
    Algebra.trdeg (FractionRing (model F.n D.src D.tgt k w)) (D.orbitRationalFibre F w) = n ∧
    ringKrullDim (D.orbitTensorRing F w) = n := by
  let A := model F.n D.src D.tgt k w
  let K := FractionRing A
  let G := Coord F.n k
  let B := D.orbitRationalFibre F w
  let E := GaugeOmega F k
  letI : Algebra K E := (D.genericOrbitFrac F w).toAlgebra
  letI : Algebra.FiniteType A G := RingHom.finiteType_algebraMap.mp (orbit_ft F.n D.src D.tgt w)
  letI : Algebra.FiniteType K B := baseFiniteType A K G
  letI : IsDomain B := by
    letI := (D.orbitRationalToFrac F w).toAlgebra
    letI := D.orbitRational_has_actual_fractionField F w
    exact (IsFractionRing.injective B (FractionRing G)).isDomain (D.orbitRationalToFrac F w)
  obtain ⟨n,hn,hd⟩ := normalized_size K E B
  exact ⟨n,hn,(ringKrullDim_eq_of_ringEquiv (D.actualGeometricCancel F w).toRingEquiv).symm.trans hd⟩

end LeanK6.Structure.Shape
