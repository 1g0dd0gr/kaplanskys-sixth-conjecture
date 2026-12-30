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

public import LeanK6.InvariantTensors.StructureConstants.MarkedGenericGauge
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
Ω-points of the generic base change of the group coordinate ring with the fibre
equations for the given tuple.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split MvPolynomial
open scoped TensorProduct
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

theorem point_of_entries {E : Type} [Field E] (ψ : Coord F.n k →+* E) :
    point F.n (ψ.comp (inc F.n k)) (ψ ∘ entries F.n k) (specializing F.n ψ) = ψ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator F.n k))
  apply MvPolynomial.ringHom_ext
  · intro r
    exact point_inc F.n (ψ.comp (inc F.n k)) (ψ ∘ entries F.n k) (specializing F.n ψ) r
  · rintro ⟨l,i,j⟩
    change point F.n (ψ.comp (inc F.n k)) (ψ ∘ entries F.n k) (specializing F.n ψ)
      (algebraMap (Polys F.n k) (Coord F.n k) (X ⟨l,i,j⟩)) = _
    rw [point_poly,eval₂Hom_X']
    rfl

theorem point_model_agrees (w : D.Entry F → k) (g : GaugeIndex F.n → GaugeOmega F k)
    (hg : IsGauge F.n g) :
    (point F.n ((genericGaugeMap F).comp (inc F.n k)) g hg).comp
      (algebraMap (model F.n D.src D.tgt k w) (Coord F.n k)) = D.genericOrbitMap F w ↔
    transformed F.n D.src D.tgt (D.extendedMarked F w) g = (genericGaugeMap F) ∘ tuple F.n D.src D.tgt w := by
  let φ := (genericGaugeMap (k := k) F).comp (inc F.n k)
  let p := point F.n φ g hg
  have hpt : p ∘ tuple F.n D.src D.tgt w = transformed F.n D.src D.tgt (D.extendedMarked F w) g :=
    point_tuple F.n D.src D.tgt w φ g hg
  rw [← hpt]
  constructor
  · intro h
    funext i
    exact DFunLike.congr_fun h (variableImage F.n D.src D.tgt k w i)
  · intro h
    apply RingHom.ext
    intro x
    obtain ⟨P,hP⟩ := x.property
    change p x.val = genericGaugeMap F x.val
    rw [← hP]
    change p (aeval (R := k) (tuple F.n D.src D.tgt w) P) = genericGaugeMap F (aeval (R := k) (tuple F.n D.src D.tgt w) P)
    rw [aeval_eq_eval₂Hom,eval_comp,eval_comp]
    have hc : p.comp (algebraMap k (Coord F.n k)) = (genericGaugeMap F).comp (algebraMap k (Coord F.n k)) :=
      RingHom.ext (point_inc F.n φ g hg)
    rw [hc,h]

abbrev overTensorPoints (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] := (E ⊗[A] G) →ₐ[E] E

def overTensorAdjunction (A E G : Type) [CommRing A] [CommRing E] [CommRing G]
    [Algebra A E] [Algebra A G] : overTensorPoints A E G ≃ (G →ₐ[A] E) :=
  (AlgHom.liftEquiv A E G E).symm

abbrev orbitTensorPoints (w : D.Entry F → k) :=
  letI : Algebra (model F.n D.src D.tgt k w) (GaugeOmega F k) := (D.genericOrbitMap F w).toAlgebra
  overTensorPoints (model F.n D.src D.tgt k w) (GaugeOmega F k) (Coord F.n k)

def genericTensorPointsEquiv (w : D.Entry F → k) :
    D.orbitTensorPoints F w ≃ D.geometricFibreGauges F w := by
  let A := model F.n D.src D.tgt k w
  let Ω := GaugeOmega F k
  let G := Coord F.n k
  let γ := genericGaugeMap (k := k) F
  let κ := γ.comp (inc F.n k)
  letI : Algebra A Ω := (D.genericOrbitMap F w).toAlgebra
  have agree (f : G →ₐ[A] Ω) : f.toRingHom.comp (algebraMap A G) = D.genericOrbitMap F w :=
    RingHom.ext f.commutes
  have hb (f : G →ₐ[A] Ω) : f.toRingHom.comp (inc F.n k) = κ :=
    RingHom.ext fun r => f.commutes (algebraMap k A r)
  have hp (f : G →ₐ[A] Ω) : point F.n κ (f ∘ entries F.n k) (specializing F.n f.toRingHom) = f.toRingHom := by
    rw [← hb f]
    exact point_of_entries F f.toRingHom
  let sendPoint (f : G →ₐ[A] Ω) : D.geometricFibreGauges F w :=
    ⟨f ∘ entries F.n k,specializing F.n f.toRingHom,
      (D.point_model_agrees F w (f ∘ entries F.n k) (specializing F.n f.toRingHom)).mp
        ((congrArg (fun φ : G →+* Ω => φ.comp (algebraMap A G)) (hp f)).trans (agree f))⟩
  let backPoint (g : D.geometricFibreGauges F w) : G →ₐ[A] Ω :=
    { toRingHom := point F.n κ g.val g.property.1
      commutes' := DFunLike.congr_fun ((D.point_model_agrees F w g.val g.property.1).mpr g.property.2) }
  let e : (G →ₐ[A] Ω) ≃ D.geometricFibreGauges F w :=
    { toFun := sendPoint, invFun := backPoint
      left_inv := fun f => AlgHom.ext fun r => DFunLike.congr_fun (hp f) r
      right_inv := fun g => Subtype.ext (point_entries F.n κ g.val g.property.1) }
  exact (overTensorAdjunction A Ω G).trans e

/-- Description of the E-valued points of the fibre E⊗[model(w)]Coord. -/
def genericTensorPointsStabilizer (w : D.Entry F → k) :
    D.orbitTensorPoints F w ≃ D.FixedMarked F (D.extendedMarked F w) :=
  (D.genericTensorPointsEquiv F w).trans (D.generic_stabilizer_translate F w).symm
end LeanK6.Structure.Shape
