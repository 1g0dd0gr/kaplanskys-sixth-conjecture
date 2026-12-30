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
public import LeanK6.InvariantTensors.StructureConstants.MarkedGenericFibreCoordinates
public import LeanK6.InvariantTensors.OrbitClosure.Closed
public import Mathlib.RingTheory.FiniteStability
/-!
The Nullstellensatz for the geometric generic gauge fibre and comparison of its
dimension with that of the marked stabilizer over the common geometric generic field.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
open scoped TensorProduct
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

private theorem finiteType_base (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] [Algebra.FiniteType A G] :
    Algebra.FiniteType E (overTensorRing A E G) := inferInstance

theorem genericTensorFiniteType (w : D.Entry F → k) : Algebra.FiniteType (GaugeOmega F k) (D.orbitTensorRing F w) := by
  let A := model F.n D.src D.tgt k w
  letI : Algebra A (GaugeOmega F k) := (D.genericOrbitMap F w).toAlgebra
  letI : Algebra.FiniteType A (Coord F.n k) := RingHom.finiteType_algebraMap.mp (orbit_ft F.n D.src D.tgt w)
  exact finiteType_base A (GaugeOmega F k) (Coord F.n k)

theorem genericTensorEval_nilradical (w : D.Entry F → k) :
    RingHom.ker (D.genericTensorEval F w).toRingHom = nilradical (D.orbitTensorRing F w) := by
  let R := D.orbitTensorRing F w
  let Ω := GaugeOmega F k
  let v := D.genericTensorEval F w
  let e := D.genericTensorPointsStabilizer F w
  letI : Algebra.FiniteType Ω R := D.genericTensorFiniteType F w
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := Ω)
  apply le_antisymm
  · intro z hz
    have allzero (f : R →ₐ[Ω] Ω) : f z = 0 := by
      have hh := congrFun (show v z = 0 from hz) (e f)
      change e.symm (e f) z = 0 at hh
      simpa only [Equiv.symm_apply_apply] using hh
    change z ∈ (⊥ : Ideal R).radical
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨_,hJ⟩
    letI : J.IsMaximal := hJ
    letI : Field (R ⧸ J) := Ideal.Quotient.field J
    letI : Algebra.FiniteType Ω (R ⧸ J) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Ω J) Ideal.Quotient.mk_surjective
    letI : Module.Finite Ω (R ⧸ J) := finite_of_finite_type_of_isJacobsonRing Ω (R ⧸ J)
    let f : R ⧸ J →ₐ[Ω] Ω := IsAlgClosed.lift
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff f f.injective).mp (allzero (f.comp (Ideal.Quotient.mkₐ Ω J))))
  · intro z hz
    have hn := mem_nilradical.mp hz
    exact (hn.map v.toRingHom).eq_zero

def reducedGenericFibreEquiv (w : D.Entry F → k) :
    ((D.orbitTensorRing F w) ⧸ nilradical (D.orbitTensorRing F w)) ≃ₐ[GaugeOmega F k]
       D.markedCoordinates F (D.extendedMarked F w) := by
  let R := D.orbitTensorRing F w
  let Ω := GaugeOmega F k
  let v := D.genericTensorEval F w
  have hk : RingHom.ker v.rangeRestrict.toRingHom = nilradical R := by
    rw [← D.genericTensorEval_nilradical F w]
    apply Ideal.ext
    intro r
    exact Subtype.ext_iff
  exact ((Ideal.quotientEquivAlgOfEq Ω hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := v.rangeRestrict) v.rangeRestrict_surjective)).trans
      (Subalgebra.equivOfEq v.range _ (D.genericTensorEval_range F w))

theorem genericFibre_dimension (w : D.Entry F → k) :
    ringKrullDim (D.orbitTensorRing F w) =
      ringKrullDim (D.markedCoordinates F (D.extendedMarked F w)) := by
  let R := D.orbitTensorRing F w
  let I := nilradical R
  let e : PrimeSpectrum R ≃o PrimeSpectrum.zeroLocus (R := R) I :=
    { toFun p := ⟨p,nilradical_le_prime p.asIdeal⟩
      invFun p := p.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  exact (Order.krullDim_eq_of_orderIso (e.trans I.primeSpectrumQuotientOrderIsoZeroLocus.symm)).trans
    (ringKrullDim_eq_of_ringEquiv (D.reducedGenericFibreEquiv F w).toRingEquiv)
end LeanK6.Structure.Shape
