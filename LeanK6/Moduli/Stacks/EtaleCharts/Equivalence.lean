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

public import LeanK6.Moduli.Stacks.EtaleCharts.TangentRank
public import LeanK6.Moduli.Stacks.EtaleCharts.Generate
public import LeanK6.Moduli.Stacks.EtaleCharts.AlgebraicEtale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic

variable {X Y : Affine} {n : ℕ}

theorem Smooth.of_formallySmooth (s : Algebra.FormallySmooth ℂ X.Coord)
    (r : ∀ x : X.C, TangentDim X x n) : Smooth X n := by
  intro x
  obtain ⟨p⟩ := (r x).rows
  exact ⟨p.standard s⟩

theorem Smooth.iff_algebraic (X : Affine) (n : ℕ) :
    Smooth X n ↔ Algebra.Smooth ℂ X.Coord ∧ ∀ x : X.C, TangentDim X x n :=
  ⟨fun h => ⟨h.algebraic,h.tangentDim⟩,fun h => by
    have := h.1
    exact .of_formallySmooth inferInstance h.2⟩

theorem Smooth.of_etale (h : Smooth Y n) (f : Regular X Y)
    (hf : RingHom.Etale f.pullCoord.toRingHom) : Smooth X n := by
  refine (Smooth.iff_algebraic _ _).mpr ⟨?_,fun x =>
    (Etale.of_ringHomEtale f hf).tangentDim x (h.tangentDim _)⟩
  apply RingHom.smooth_algebraMap.mp
  rw [← f.pullCoord.comp_algebraMap]
  exact (RingHom.smooth_algebraMap.mpr h.algebraic).comp
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hf).2

end LeanK6.Divisibility.Algebraic
end
