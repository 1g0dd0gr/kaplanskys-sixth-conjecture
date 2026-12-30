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

public import LeanK6.InvariantTensors.StructureConstants.Move
public import LeanK6.InvariantTensors.StructureConstants.Preserve
public import LeanK6.InvariantTensors.StructureConstants.Classes
public import LeanK6.InvariantTensors.OrbitClosure.FromClosedOrbit
public import LeanK6.InvariantTensors.StructureConstants.MarkedOrbitByDimension
public import LeanK6.InvariantTensors.FusionRules.Average

/-! # Closedness and the limiting trivalent basis of §5.4 -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Fusion LeanK6.Closure
open LeanK6.Ultra Filter

variable {S : Type} [Fintype S] [DecidableEq S] (D : Shape S) (F : Rules S)
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The unit and cup/cap contractions have nonzero values. They force the
same subgroup of simple scalars at every point of the closure. The rest
of each stabilizer consists of finitely many translates. -/
theorem finite_relative {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (y : D.Entry F → k) (hy : OnClosure F.n D.src D.tgt x y) :
    (relative F.n D.src D.tgt x y).Finite := by
  have hi : F.LeftInverse (D.assoc F y) :=
    hy.leftInverse (D.assoc_regular F) fun g hg =>
      (T.rebase g hg).leftInverse _ (D.fits_move F T x ht g hg)
  have ha : F.Averaging (D.assoc F y) :=
    hy.averaging (D.assoc_regular F) fun g hg =>
      (T.rebase g hg).averaging _ (D.fits_move F T x ht g hg)
  exact F.marked_classes D.src D.tgt x y _ hi ha (D.tensor_fixed F y) (D.common F x y hy hc)

/-- Even if the trivalent gauges themselves do not have limits, the
limiting structural tuple is related to the original one by a single
change of trivalent bases over the valued extension. -/
theorem limiting_basis {k : Type} [NormedField k] [IsUltrametricDist k] [IsAlgClosed k]
    [CharZero k] (T : Trivalent F V k) (x : D.Entry F → k)
    (ht : T.Fits (D.assoc F x)) (hc : ∀ m, D.bubble F x m ≠ 0)
    (z : D.Entry F → bounded k)
    (hz : ∀ᶠ n in LeanK6.Ultra.U, ∃ g, IsGauge F.n g ∧
      transformed F.n D.src D.tgt x g = atIndex n ∘ z) :
    ∃ g, IsGauge F.n g ∧
      transformed F.n D.src D.tgt (base k ∘ x) g = reduce k ∘ z :=
  limit_change_of_basis_of_closed F.n D.src D.tgt x
    (D.same_orbit_by_marked_dimension F T x ht hc) z hz

end LeanK6.Structure.Shape
