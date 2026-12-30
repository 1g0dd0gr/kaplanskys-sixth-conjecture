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

public import LeanK6.Rigidity.SphereComparisons.Multiplicity
public import LeanK6.ColoredSpheres.RibbonOperators.Loops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5300
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800

/-! §5.1. A braid preserving a word acts by postcomposition. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J] {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)

section Post
variable (i : Fin n) (w : List (Fin n))
local notation "M" => intertwinerSpace e i (Label.act (word e w))

def postcompositionActionAt (g : DiskBraids.colored w) : Module.End k M where
  toFun f := ⟨(artinLoops e T w g).val.toLinearMap.comp f.val, by
    intro z x
    rw [LinearMap.comp_apply, f.property z x, LinearMap.comp_apply]
    exact (loop_walk (letter e) T (artinLoops e T w g)).equiv z _⟩
  map_add' f f' := Subtype.ext (by
    apply LinearMap.ext
    intro x
    exact (map_add (artinLoops e T w g).val (f.val x) (f'.val x)))
  map_smul' c f := Subtype.ext (by
    apply LinearMap.ext
    intro x
    exact map_smul (artinLoops e T w g).val c (f.val x))

def postcompositionAction : DiskBraids.colored w →* Module.End k M where
  toFun := postcompositionActionAt e T i w
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (artinLoops e T w 1).val (f.val x) = f.val x
    rw [map_one]
    rfl
  map_mul' g g' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (artinLoops e T w (g * g')).val (f.val x) =
      (artinLoops e T w g).val ((artinLoops e T w g').val (f.val x))
    rw [map_mul]
    rfl

theorem postcompositionAction_apply (g : DiskBraids.colored w) (f : M) (x : Fin (d i) → k) :
    (postcompositionAction e T i w g f).val x = (artinLoops e T w g).val (f.val x) := rfl

end Post

theorem loop_trace (w : List (Fin n)) (g : DiskBraids.colored w) :
    LinearMap.trace k _ (artinLoops e T w g).val.toLinearMap =
      ∑ i, (d i : k) * LinearMap.trace k _ (postcompositionAction e T i w g) :=
  trace_on_multiplicity_spaces e (word e w).act _ (fun i => postcompositionAction e T i w g)
    (fun _ _ _ => rfl)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
