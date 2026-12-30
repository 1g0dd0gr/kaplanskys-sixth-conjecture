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

public import LeanK6.Rigidity.StableArcs.ArcAtlas
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


namespace Family
variable {P : Pattern m} (X : Family P R) (v : Option (Fin m) → Rˣ)

def lifted (z : Option (Fin m)) : Rˣ :=
  (X.chartAt z).transport (X.chart_maps z) (X.chart_unit z) (v z)

variable [Algebra ℂ R]

structure Model where
  frame : Frame P.chart 1 R
  ratios : (Ratios.Data.coordinates frame.base).Rel X.ratios
  seam : frame.sectionVal (.inr (Tree.cut P.seam)) = X.δ
  vectors : ∀ z, (X.chartAt z).Jets (evalAt (P := P) (Ratios.Data.coordinates frame.base) z)
    (v z) (frame.coeff (.inl z))

omit [Algebra ℂ R] in
theorem evalAt_eq {d : Ratios.Data m R} (h : d.Rel X.ratios) (z : Option (Fin m)) :
    evalAt (P := P) d z = evalAt (P := P) X.ratios z := by
  rcases z with _|i
  · rfl
  · exact h.read _ _ _

def present : X.Model v where
  frame := X.framed (X.lifted v)
  ratios := X.fits.represents
  seam := X.seam_eq _
  vectors z := by
    rw [X.evalAt_eq (show (Ratios.Data.coordinates (X.framed (X.lifted v)).base).Rel X.ratios from
      X.fits.represents)]
    exact (X.chartAt z).lift (X.chart_maps z) (X.chart_unit z) (v z)

namespace Model
variable {X v} (Y : X.Model v)

def slice : Slice P.chart 1 R where
  shape := Y.frame.base.shape
  root := Y.frame.base.normal
  admissible := by simp only [pow_one]; exact Y.frame.base.admissible

theorem slice_base : Y.slice.base = Y.frame.base :=
  Coarse.ext rfl (funext fun _ => pow_one _)

def normal : R := Y.slice.eval (Slice.parameter P.seam 1)

theorem normal_eq : Y.normal = ↑(Y.frame.coeff (.inr (Tree.cut P.seam))) * X.δ := by
  rw [normal,Slice.eval_parameter]
  change Y.frame.base.normal P.seam = _
  rw [Y.frame.normal_eq P.seam,Y.seam,pow_one]

def place (z : Option (Fin m)) : R :=
  z.elim X.pole (fun i => X.gauge.inverse
    ((Ratios.Data.coordinates Y.slice.base).read P.u i P.b))

theorem place_eq (i : Fin m) : Y.place (some i) = X.pos i := by
  simp only [place,Option.elim_some,Y.slice_base,Y.ratios.read]
  exact X.gauge.inverse_eq (X.gauge_maps i)

def tangent (z : Option (Fin m)) : R :=
  (X.chartAt z).retract (evalAt (P := P) (Ratios.Data.coordinates Y.slice.base) z)
    (Y.frame.coeff (.inl z))

theorem tangent_eq (z : Option (Fin m)) : Y.tangent z = (v z : R) := by
  rw [tangent,Y.slice_base,(X.chartAt z).retract_eq (Y.vectors z)]

end Model
end Family

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
