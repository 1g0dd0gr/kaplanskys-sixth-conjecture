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

public import LeanK6.Moduli.RootStacks.Equations.BundleDiagonal
public import LeanK6.Moduli.RootStacks.Equations.RootExtension
public import LeanK6.Moduli.Stacks.Properness.Descent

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

namespace Bundle

open Affine

theorem extension (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    ExtensionAtClosedFields (source m r) (target m r) := by
  intro K _ _ _ O _ _ x
  obtain ⟨i,t,rfl⟩ := Gather.factor_domain (Object r) x
  obtain ⟨j,y,⟨f⟩⟩ := Slice.extend O (chartPoints (tree i) r K t)
  obtain ⟨u,hu⟩ := (chartPoints (tree j) r O).surjective y
  obtain ⟨a,ha⟩ := (arrowPoints (tree i) (tree j) r K).surjective
    ⟨chartPoints (tree i) r K t,y.push (algebraMap O K),f⟩
  refine ⟨(objIn r j).app u,(arrowIn r i j).app a,?_,?_⟩
  · rw [source_in]
    apply congrArg (objIn r i).app
    apply (chartPoints (tree i) r K).injective
    rw [source_points,ha]
  · rw [target_in,Regular.generic_app]
    apply congrArg (objIn r j).app
    apply (chartPoints (tree j) r K).injective
    rw [target_points,ha,generic,chart_natural,hu]
    rfl

theorem proper (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    ProperByValuations (source m r) (target m r) :=
  valuative_iff_properByValuations.mp ((valuative_iff_extension _ _).mpr (extension m r))

end Bundle

end LeanK6.Divisibility.RootAlgebra
end
