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

public import LeanK6.Rigidity.BoundaryForms.Axes
public import LeanK6.Rigidity.BoundaryForms.FourPoint
public import LeanK6.Rigidity.BoundaryStrata.Detect

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (hn : 5 ≤ n)
    {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Twisted m r →* G) (onto : Function.Surjective f) (ρ : G →* End ℂ V)
    (ss : Semisimple ρ) (a : H1 ρ)

include hn onto ss in
theorem detect_faces (hm : 2 ≤ m)
    (h : ∀ d : Partition n, (system hm (ρ.comp f)).pullH (rootFace e d r)
      (orderedPull hm ρ f a) = 0) : a = 0 := by
  have v := RootForms.Normalization.detect e hm hn (system hm (ρ.comp f))
    (semisimple hm (ρ.comp f) (ss.onto onto)) (orderedPull hm ρ f a) h
  have w := (descend_zero hm (ρ.comp f) (Cochain.restrict ρ f a)).mp v
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  let p := Cochain.rep ρ z
  exact (class_zero p).mpr (p.principal_of_surjective f onto ((restriction_zero p f).mp w))


end LeanK6.Divisibility.RootForms
end
