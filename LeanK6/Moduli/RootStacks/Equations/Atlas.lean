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

public import LeanK6.Moduli.RootStacks.Equations.Represent
public import LeanK6.Moduli.RootStacks.Equations.Geometric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open CategoryTheory

def algebraPoints (A : Affine) (R : Type) [CommRing R] [Algebra ℂ R] :
    A.Pt R ≃ (A.Coord →ₐ[ℂ] R) where
  toFun := Affine.evaluate
  invFun f := Affine.push f A.universal
  left_inv := Affine.push_evaluate
  right_inv _ := Affine.coord_ext (Affine.push_evaluate _)

variable {U : Tree m} [Fact (2 ≤ m)] [NeZero r]

def arrowChart (T U : Tree m) (r : ℕ) [NeZero r] : Affine :=
  (ArrowPoint.Represents.affine T U r).choose

def genericArrow (T U : Tree m) (r : ℕ) [NeZero r] :
    ArrowPoint T U r (arrowChart T U r).Coord :=
  (ArrowPoint.Represents.affine T U r).choose_spec.choose

theorem represents (T U : Tree m) (r : ℕ) [NeZero r] :
    (genericArrow T U r).Represents :=
  (ArrowPoint.Represents.affine T U r).choose_spec.choose_spec

def arrowPoints (T U : Tree m) (r : ℕ) [NeZero r] (R : Type) [CommRing R] [Algebra ℂ R] :
    (arrowChart T U r).Pt R ≃ ArrowPoint T U r R :=
  (algebraPoints _ _).trans ((represents T U r).points R)

theorem arrowPoints_apply (x : (arrowChart T U r).Pt R) :
    arrowPoints T U r R x = ArrowPoint.push (Affine.evaluate x) (genericArrow T U r) := rfl

theorem arrow_natural (φ : R →ₐ[ℂ] S) (x : (arrowChart T U r).Pt R) :
    arrowPoints T U r S (Affine.push φ x) = ArrowPoint.push φ (arrowPoints T U r R x) := by
  rw [arrowPoints_apply,arrowPoints_apply,ArrowPoint.push_comp,Affine.comp_evaluate]

def source (T U : Tree m) (r : ℕ) [NeZero r] : Regular (arrowChart T U r) (chart T r) :=
  Regular.ofCoord (genericArrow T U r).source.eval

def target (T U : Tree m) (r : ℕ) [NeZero r] : Regular (arrowChart T U r) (chart U r) :=
  Regular.ofCoord (genericArrow T U r).target.eval

theorem source_etale (T U : Tree m) (r : ℕ) [NeZero r] :
    (source T U r).pullCoord.toRingHom.Etale := by
  rw [source,Regular.pullCoord_ofCoord]
  exact (represents T U r).source_etale

theorem target_etale (T U : Tree m) (r : ℕ) [NeZero r] :
    (target T U r).pullCoord.toRingHom.Etale := by
  rw [target,Regular.pullCoord_ofCoord]
  exact (represents T U r).target_etale

theorem source_points (x : (arrowChart T U r).Pt R) :
    chartPoints T r R ((source T U r).app x) = (arrowPoints T U r R x).source := by
  rw [source,Regular.ofCoord_app,chart_natural,arrowPoints_apply]
  change (Slice.universal T r).push _ = _
  exact congrArg (fun z => Slice.push (Affine.evaluate x).toRingHom z)
    (Slice.universal_eval (genericArrow T U r).source)

theorem target_points (x : (arrowChart T U r).Pt R) :
    chartPoints U r R ((target T U r).app x) = (arrowPoints T U r R x).target := by
  rw [target,Regular.ofCoord_app,chart_natural,arrowPoints_apply]
  change (Slice.universal U r).push _ = _
  exact congrArg (fun z => Slice.push (Affine.evaluate x).toRingHom z)
    (Slice.universal_eval (genericArrow T U r).target)

def analyticArrow (p : (arrowChart T U r).C) :
    interpret T r ((source T U r).app p) ⟶ interpret U r ((target T U r).app p) :=
  (Slice.chartArrows _ _) (by rw [source_points,target_points]; exact (arrowPoints T U r ℂ p).arrow)

end LeanK6.Divisibility.RootAlgebra
end
