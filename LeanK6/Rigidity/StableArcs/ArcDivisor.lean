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

public import LeanK6.Rigidity.StableArcs.ArcLabels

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

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Polynomial
open NodeFamily
variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)


namespace Labels
variable {p x} (L : Labels p x m) (F : Smoothing p x) (Y : L.family.Model (L.vectors F))

def normalUnit : (BaseRing p x)ˣ :=
  Y.frame.coeff (.inr (Tree.cut L.P.seam)) * derivative p x F

theorem transverse : Y.normal = ↑(L.normalUnit F Y) * regular p x X := by
  rw [Y.normal_eq,normalUnit,Units.val_mul,mul_assoc,← parameter_coordinate p x F]
  rfl

theorem pullback :
    (Slice.divisorIdeal L.P.seam 1).map Y.slice.eval.toRingHom =
      Ideal.span {regular p x X} := by
  rw [Slice.divisorIdeal,Ideal.map_span,Set.image_singleton]
  change Ideal.span {Y.normal} = _
  rw [L.transverse F Y,Ideal.span_singleton_mul_left_unit (L.normalUnit F Y).isUnit]

def coordinate : BaseRing p x := Y.normal * ↑(L.normalUnit F Y)⁻¹

theorem coordinate_eq : L.coordinate F Y = regular p x X := by
  rw [coordinate,L.transverse F Y,mul_comm _ (regular p x X),mul_assoc,Units.mul_inv,mul_one]

def tangent (z : Option (Fin m)) : BaseRing p x :=
  Y.tangent z * if moving p x (L.e z) then ↑(derivative p x F) * L.coordinate F Y else 1

def slots (j : RawSlot p.length) : BaseRing p x :=
  Sum.elim (Y.place ∘ L.e.symm) (L.tangent F Y ∘ L.e.symm) j

theorem place_formula (i : Fin p.length) :
    L.slots F Y (.inl i) = regular p x (position p x i) := by
  obtain ⟨_|k,rfl⟩ := L.e.surjective i
  · rw [slots,Sum.elim_inl,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  rw [slots,Sum.elim_inl,Function.comp_apply,Equiv.symm_apply_apply,Y.place_eq]
  rfl

theorem tangent_formula (i : Fin p.length) :
    L.slots F Y (.inr i) =
      regular p x (C (vector p x i)) * if moving p x i then regular p x delta else 1 := by
  rw [slots,Sum.elim_inr,Function.comp_apply,tangent,Y.tangent_eq,L.coordinate_eq F Y,
    ← parameter_coordinate p x F,Equiv.apply_symm_apply]
  change regular p x (C (vector p x (L.e (L.e.symm i)))) * _ = _
  rw [Equiv.apply_symm_apply]

end Labels

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
