/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Finite free resolutions over a left noetherian enveloping algebra.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.FreeResolution
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v


structure Term (T : Type v) [Ring T] where
  V : Type v
  [add : AddCommGroup V]
  [mod : Module T V]
  [finite : Module.Finite T V]

attribute [instance] Term.add Term.mod Term.finite

namespace Term
variable {T : Type v} [Ring T] (X : Term T)

def width : ℕ := (Module.Finite.exists_fin' T X.V).choose

def free : Term T := ⟨Fin X.width → T⟩

def cover : X.free.V →ₗ[T] X.V := (Module.Finite.exists_fin' T X.V).choose_spec.choose

theorem cover_surj : Function.Surjective X.cover :=
  (Module.Finite.exists_fin' T X.V).choose_spec.choose_spec

variable [IsNoetherianRing T]

def syzygy : Term T := ⟨↥(ker X.cover)⟩

def tower : ℕ → Term T
  | 0 => X
  | i+1 => (tower i).syzygy

/-- Cell 0 is the module being resolved, and cells i+1 are finite free. -/
def cell : ℕ → Term T
  | 0 => X
  | i+1 => (X.tower i).free

theorem cell_free (i : ℕ) : Module.Free T (X.cell (i+1)).V := by
  change Module.Free T (Fin (X.tower i).width → T)
  infer_instance

theorem cell_projective (i : ℕ) : Module.Projective T (X.cell (i+1)).V := by
  let _ := X.cell_free i
  infer_instance

def diff : ∀ i, (X.cell (i+1)).V →ₗ[T] (X.cell i).V
  | 0 => X.cover
  | i+1 => (ker (X.tower i).cover).subtype.comp (X.tower (i+1)).cover

theorem diff_onto : Function.Surjective (X.diff 0) := X.cover_surj

theorem diff_exact (i : ℕ) : range (X.diff (i+1)) = ker (X.diff i) := by
  have hr : range (X.diff (i+1)) = ker (X.tower i).cover := by
    change range ((ker (X.tower i).cover).subtype.comp (X.tower (i+1)).cover) = _
    rw [range_comp,range_eq_top.mpr (X.tower (i+1)).cover_surj,Submodule.map_top,
      Submodule.range_subtype]
  rw [hr]
  cases i with
  | zero => rfl
  | succ i =>
    exact (ker_comp_of_ker_eq_bot (X.tower (i+1)).cover
      (Submodule.ker_subtype (ker (X.tower i).cover))).symm

end Term
end Divisibility.InvariantHomology.FreeResolution
