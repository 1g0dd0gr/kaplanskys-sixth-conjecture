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

public import LeanK6.InvariantTensors.StructureConstants.MarkedReducedStabilizer
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing

/-!
The geometric generic orbit fibre of §5.4 over a common field containing the entries
of the universal gauge.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)

local instance coordDomain : IsDomain (Coord F.n k) := domain F.n k
local instance modelDomain (w : D.Entry F → k) : IsDomain (model F.n D.src D.tgt k w) :=
  model_domain F.n D.src D.tgt k w

abbrev GaugeOmega (k : Type) [Field k] := AlgebraicClosure (FractionRing (Coord F.n k))

def genericGaugeMap : Coord F.n k →+* GaugeOmega F k :=
  (algebraMap (FractionRing (Coord F.n k)) (GaugeOmega F k)).comp
    (algebraMap (Coord F.n k) (FractionRing (Coord F.n k)))

theorem genericGaugeMap_injective : Function.Injective (genericGaugeMap (k := k) F) :=
  (algebraMap (FractionRing (Coord F.n k)) (GaugeOmega F k)).injective.comp (IsFractionRing.injective _ _)

def genericOrbitMap (w : D.Entry F → k) : model F.n D.src D.tgt k w →+* GaugeOmega F k :=
  (genericGaugeMap F).comp (algebraMap (model F.n D.src D.tgt k w) (Coord F.n k))

theorem genericOrbitMap_injective (w : D.Entry F → k) : Function.Injective (D.genericOrbitMap F w) :=
  (genericGaugeMap_injective F).comp (fun _ _ e => Subtype.ext e)

def genericOrbitFrac (w : D.Entry F → k) :
    FractionRing (model F.n D.src D.tgt k w) →+* GaugeOmega F k :=
  IsFractionRing.lift (D.genericOrbitMap_injective F w)

theorem genericOrbitFrac_restrict (w : D.Entry F → k) (a : model F.n D.src D.tgt k w) :
    D.genericOrbitFrac F w (algebraMap _ _ a) = D.genericOrbitMap F w a :=
  IsFractionRing.lift_algebraMap _ _

def extendedMarked (w : D.Entry F → k) : D.Entry F → GaugeOmega F k :=
  ((genericGaugeMap F).comp (inc F.n k)) ∘ w

def genericMatrix : GaugeIndex F.n → GaugeOmega F k := (genericGaugeMap F) ∘ entries F.n k

theorem genericMatrix_ok : IsGauge F.n (genericMatrix (k := k) F) :=
  specializing F.n (genericGaugeMap F)

def geometricFibreGauges (w : D.Entry F → k) :=
  {g : GaugeIndex F.n → GaugeOmega F k // IsGauge F.n g ∧
    transformed F.n D.src D.tgt (D.extendedMarked F w) g = (genericGaugeMap F) ∘ tuple F.n D.src D.tgt w}

theorem generic_target (w : D.Entry F → k) :
    (genericGaugeMap F) ∘ tuple F.n D.src D.tgt w =
      transformed F.n D.src D.tgt (D.extendedMarked F w) (genericMatrix F) :=
  map_tuple F.n D.src D.tgt w (genericGaugeMap F)

def generic_stabilizer_translate (w : D.Entry F → k) :
    D.FixedMarked F (D.extendedMarked F w) ≃ D.geometricFibreGauges F w := by
  let g := genericMatrix (k := k) F
  have hg : IsGauge F.n g := genericMatrix_ok F
  let x := D.extendedMarked F w
  refine
    { toFun := fun u => ⟨compose F.n g u.val,compose_ok _ hg u.property.1,?_⟩
      invFun := fun v => ⟨compose F.n (flip F.n g) v.val,compose_ok _ (flip_ok _ hg) v.property.1,?_⟩
      left_inv := fun u => Subtype.ext (remove_rep F g _ hg)
      right_inv := fun v => Subtype.ext ?_ }
  · rw [← transformed_compose,u.property.2,D.generic_target]
  · rw [← transformed_compose,v.property.2,D.generic_target]
    exact cancel _ _ _ _ hg
  · have h := remove_rep F (flip F.n g) v.val (flip_ok _ hg)
    have hh : flip F.n (flip F.n g) = g := by
      funext ⟨i,b,r,s⟩
      cases b <;> rfl
    simpa only [hh] using h
end LeanK6.Structure.Shape
