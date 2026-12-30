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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Difference

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

variable (l : U →ₐ[R] W) (r : V →ₐ[R] W) (s : V →ₐ[R] R)

def residue : W →ₗ[R] ((W × R) ⧸ LinearMap.range (difference l r s)) :=
  (LinearMap.range (difference l r s)).mkQ.comp (LinearMap.inl R W R)

theorem residue_left (u : U) : residue l r s (l u) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨(-u, 0), by simp⟩

theorem residue_right (v : V) : residue l r s (r v) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(0, v) - (algebraMap R U (s v), algebraMap R V (s v)), ?_⟩
  rw [map_sub, difference_constant]
  simp

theorem residue_surjective : Function.Surjective (residue l r s) := by
  intro z
  obtain ⟨⟨w,a⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨w, Eq.symm ?_⟩
  change (LinearMap.range (difference l r s)).mkQ (w, a) =
    (LinearMap.range (difference l r s)).mkQ (w, 0)
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(algebraMap R U a, algebraMap R V a), ?_⟩
  simp

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
