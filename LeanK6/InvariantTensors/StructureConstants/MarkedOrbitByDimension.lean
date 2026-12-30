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
public import LeanK6.InvariantTensors.StructureConstants.MarkedNormalizedGenericFibre
public import LeanK6.TensorNorms.SimpleObjects.MarkedOmegaCover
/-!
Compare the orbit dimensions using the stabilizers and the common
ambient function field of the two orbit points.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Closure LeanK6.Fusion Split
open scoped TensorProduct nonZeroDivisors
variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)
local instance isoCoordDomain : IsDomain (Coord F.n k) := domain F.n k
local instance isoModelDomain (w : D.Entry F → k) : IsDomain (model F.n D.src D.tgt k w) :=
  model_domain F.n D.src D.tgt k w

private theorem pure_from_base (A K G : Type) [CommRing A] [CommRing K] [CommRing G]
    [Algebra A K] [Algebra A G] (a : A) :
    algebraMap K (overTensorRing A K G) (algebraMap A K a) = actualPureTensor A K G 1 (algebraMap A G a) :=
  Algebra.TensorProduct.tmul_one_eq_one_tmul a

def rationalOrbitFieldInclusion (w : D.Entry F → k) :
    FractionRing (model F.n D.src D.tgt k w) →+* FractionRing (Coord F.n k) :=
  (D.orbitRationalToFrac F w).comp (algebraMap _ (D.orbitRationalFibre F w))

theorem rationalOrbitField_restrict (w : D.Entry F → k) (a : model F.n D.src D.tgt k w) :
    D.rationalOrbitFieldInclusion F w (algebraMap _ _ a) = (algebraMap (Coord F.n k) (FractionRing (Coord F.n k))) a := by
  let A := model F.n D.src D.tgt k w
  let G := Coord F.n k
  let e := D.orbitRationalToFrac F w
  exact (congrArg e (pure_from_base A (FractionRing A) G a)).trans (D.orbitRationalToFrac_group F w (a : G))

def commonFieldTrdeg : Cardinal :=
  letI := ((algebraMap (Coord F.n k) (FractionRing (Coord F.n k))).comp (inc F.n k)).toAlgebra
  Algebra.trdeg k (FractionRing (Coord F.n k))

def relativeFieldTrdeg (w : D.Entry F → k) : Cardinal :=
  letI := (D.rationalOrbitFieldInclusion F w).toAlgebra
  Algebra.trdeg (FractionRing (model F.n D.src D.tgt k w)) (FractionRing (Coord F.n k))

private theorem frac_preserves_trdeg (r b L : Type) [Field r] [CommRing b] [IsDomain b] [Field L]
    [Algebra r b] [Algebra b L] [IsFractionRing b L] [Algebra r L]
    (he : ∀ c : r, algebraMap r L c = algebraMap b L (algebraMap r b c)) :
    Algebra.trdeg r b = Algebra.trdeg r L := by
  letI : IsScalarTower r b L := IsScalarTower.of_algebraMap_eq he
  letI : FaithfulSMul b L := (faithfulSMul_iff_algebraMap_injective b L).mpr (IsFractionRing.injective b L)
  letI : Algebra.IsAlgebraic b L := IsLocalization.isAlgebraic L b⁰
  have h := trdeg_add_eq r b (A := L)
  rwa [trdeg_eq_zero (R := b) (A := L),add_zero] at h

private theorem field_trdeg_sum (r K L : Type) [Field r] [Field K] [Field L]
    [Algebra r K] [Algebra K L] [Algebra r L]
    (he : ∀ c : r, algebraMap r L c = algebraMap K L (algebraMap r K c)) :
    Algebra.trdeg r K + Algebra.trdeg K L = Algebra.trdeg r L := by
  letI : IsScalarTower r K L := IsScalarTower.of_algebraMap_eq he
  exact trdeg_add_eq r K

theorem rationalFieldTrdeg_eq (w : D.Entry F → k) :
    Algebra.trdeg (FractionRing (model F.n D.src D.tgt k w)) (D.orbitRationalFibre F w) = D.relativeFieldTrdeg F w := by
  let A := model F.n D.src D.tgt k w
  let K := FractionRing A
  let G := Coord F.n k
  let B := D.orbitRationalFibre F w
  let L := FractionRing G
  letI : Algebra B L := (D.orbitRationalToFrac F w).toAlgebra
  letI : Algebra K L := (D.rationalOrbitFieldInclusion F w).toAlgebra
  letI : IsFractionRing B L := D.orbitRational_has_actual_fractionField F w
  letI : IsDomain B := (IsFractionRing.injective B L).isDomain (D.orbitRationalToFrac F w)
  exact frac_preserves_trdeg K B L (fun _ => rfl)

theorem orbitTrdeg_add_relative (w : D.Entry F → k) :
    Algebra.trdeg k (model F.n D.src D.tgt k w) + D.relativeFieldTrdeg F w = commonFieldTrdeg (k := k) F := by
  let A := model F.n D.src D.tgt k w
  let G := Coord F.n k
  let K := FractionRing A
  let L := FractionRing G
  letI : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  letI : Algebra K L := (D.rationalOrbitFieldInclusion F w).toAlgebra
  letI : Algebra k L := ((algebraMap G L).comp (inc F.n k)).toAlgebra
  have hA := frac_preserves_trdeg k A K (fun _ => rfl)
  have hL := field_trdeg_sum k K L (fun c => (D.rationalOrbitField_restrict F w (algebraMap k A c)).symm)
  exact (congrArg (· + Algebra.trdeg K L) hA).trans hL

theorem orbitTrdeg_eq_of_geometric_fibre_dimension (x y : D.Entry F → k)
    (hxy : ringKrullDim (D.orbitTensorRing F x) = ringKrullDim (D.orbitTensorRing F y)) :
    Algebra.trdeg k (model F.n D.src D.tgt k x) = Algebra.trdeg k (model F.n D.src D.tgt k y) := by
  obtain ⟨m,hm,hxm⟩ := D.orbitFibre_normalized_size F x
  obtain ⟨n,hn,hyn⟩ := D.orbitFibre_normalized_size F y
  have hd := hxm.symm.trans (hxy.trans hyn)
  have hmn : m = n := by exact_mod_cast hd
  subst n
  have hx := (D.rationalFieldTrdeg_eq F x).symm.trans hm
  have hy' := (D.rationalFieldTrdeg_eq F y).symm.trans hn
  have e := (D.orbitTrdeg_add_relative F x).trans (D.orbitTrdeg_add_relative F y).symm
  rw [hx,hy'] at e
  exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.natCast_lt_aleph0).mp e

theorem orbitTrdeg_eq_by_marked [CharZero k]
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    Algebra.trdeg k (model F.n D.src D.tgt k x) = Algebra.trdeg k (model F.n D.src D.tgt k y) :=
  D.orbitTrdeg_eq_of_geometric_fibre_dimension F x y (D.common_geometric_fibre_dimension F T x ht hc y hy)

theorem same_orbit_by_marked_dimension [CharZero k] [IsAlgClosed k]
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    ∃ g, IsGauge F.n g ∧ transformed F.n D.src D.tgt x g = y := by
  letI := model_finite F.n D.src D.tgt k x
  apply same_orbit F.n D.src D.tgt x y hy
  exact injective_of_dim _ (onto_surj F.n D.src D.tgt x y hy)
    (D.orbitTrdeg_eq_by_marked F T x ht hc y hy).le

end LeanK6.Structure.Shape

namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.GroundField Matrix Module LeanK6.Rigidity LeanK6.Structure
open LeanK6.Structure.Shape LeanK6.IntegralTensors.Orbit LeanK6.Closure Split
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K] [IsAlgClosed K]

theorem native_same_orbit_by_marked_dimension (y : T.shape.Entry T.rules → K)
    (hy : OnClosure T.rules.n T.shape.src T.shape.tgt T.tuple y) :
    ∃ g, IsGauge T.rules.n g ∧ transformed T.rules.n T.shape.src T.shape.tgt T.tuple g = y := by
  let D := T.shape
  let F := T.rules
  let κ := originalIntoGaugeOmega F (k := K)
  letI : CharZero (GaugeOmega F K) := charZero_of_injective_ringHom κ.injective
  obtain ⟨cx,cy⟩ := T.native_omega_marked_covers y hy
  have dx := D.marked_stabilizer_point_dimension_of_cover F (κ ∘ T.tuple) cx
  have dy := D.marked_stabilizer_point_dimension_of_cover F (κ ∘ y) cy
  have hd := (D.genericFibre_dimension F T.tuple).trans (dx.trans
    (dy.symm.trans (D.genericFibre_dimension F y).symm))
  letI : IsDomain (model F.n D.src D.tgt K T.tuple) := model_domain F.n D.src D.tgt K T.tuple
  letI : IsDomain (model F.n D.src D.tgt K y) := model_domain F.n D.src D.tgt K y
  letI := model_finite F.n D.src D.tgt K T.tuple
  apply same_orbit F.n D.src D.tgt T.tuple y hy
  exact injective_of_dim _ (onto_surj F.n D.src D.tgt T.tuple y hy)
    (D.orbitTrdeg_eq_of_geometric_fibre_dimension F T.tuple y hd).le
end LeanK6.Simple.Data
