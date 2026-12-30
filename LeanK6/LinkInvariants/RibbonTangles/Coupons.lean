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

public import LeanK6.LinkInvariants.RibbonTangles.Wire

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The five kinds of local diagrams (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Signed

variable (U V W Z : Signed ρ T hs)

/-- Bend a permitted structural map into an invariant column. -/
theorem point {f : Matrix V.V U.V K} (hf : Rep.Hom U.P V.P f)
    (h : U.chart.front.Map V.chart.front f) :
    Arrow unit (U.wire V) (Rep.column f) :=
  ⟨(Rep.bend_iff U.P V.P hs _).mpr hf,h.column U.chart.duality⟩

theorem compose :
    Arrow ((V.wire W).tensor (U.wire V)) (U.wire W)
      (Rep.composeCables T U.P V.P W.P) :=
  ⟨Rep.compose_map T U.P V.P W.P hs,
   ((V.wire W).chart.cross (U.wire V).chart).over.trans
     (V.chart.duality.down.eat U.chart.back W.chart.front)⟩

theorem product :
    Arrow ((U.wire V).tensor (W.wire Z)) ((U.tensor W).wire (V.tensor Z))
      (Rep.weave T U.P V.P W.P Z.P) := by
  refine ⟨Rep.weave_map T U.P V.P W.P Z.P,?_⟩
  have h := (Grid.Map.assoc' (U.wire V).chart.front W.chart.back Z.chart.front).trans
    (((U.wire V).chart.cross W.dual.chart).over.tensorRight Z.chart.front)
  have k := (((Grid.Map.assoc' W.chart.back U.chart.back V.chart.front).tensorRight
      Z.chart.front).trans (Grid.Map.assoc (W.chart.back.tensor U.chart.back)
      V.chart.front Z.chart.front)).trans
    ((Grid.Map.pull' (W.chart.back.tensor U.chart.back) (Equiv.prodComm U.V W.V)).tensorRight
      (V.tensor Z).chart.front)
  rw [Rep.weave,Rep.regroup,Rep.shift_trans,Rep.shift_trans,Rep.shift_right,Rep.shift_right]
  exact h.trans k

theorem pairing :
    Arrow ((U.wire V).tensor (V.wire U)) unit (Rep.traceOut K U.V V.V) :=
  ⟨Rep.trace_out U.P V.P hs,U.chart.duality.down'.cap V.chart.duality.down⟩

theorem inverse_pairing :
    Arrow unit ((U.wire V).tensor (V.wire U)) (Rep.traceIn K V.V U.V) :=
  ⟨Rep.trace_in V.P U.P hs,U.chart.duality.up'.cup V.chart.duality.up⟩

theorem composition_columns (g : Matrix W.V V.V K) (f : Matrix V.V U.V K)
    (hg : Rep.Hom V.P W.P g) :
    Rep.composeCables T U.P V.P W.P * tall (Rep.column g) (Rep.column f) =
      Rep.column (g*f) := by
  rw [tall_eq,← Matrix.mul_assoc,Rep.compose_eval T U.P V.P W.P hs g f hg]
  ext x y
  rw [Rep.mul_shift]
  rfl

theorem product_columns (f : Matrix V.V U.V K) (g : Matrix Z.V W.V K)
    (hf : Rep.Hom U.P V.P f) :
    Rep.weave T U.P V.P W.P Z.P * tall (Rep.column f) (Rep.column g) =
      Rep.column (f ⊗ₖ g) := by
  rw [tall_eq,← Matrix.mul_assoc,Rep.weave_eval T U.P V.P W.P Z.P hs f g hf]
  ext x y
  rw [Rep.mul_shift]
  rfl

end Signed
end LeanK6.Ribbon
