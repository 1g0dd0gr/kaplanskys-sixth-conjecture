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

public import LeanK6.Rigidity.StableArcs.MarkCurve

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


namespace Fractional
variable (L : Fractional R) {q x t v : R}

def translate (x : R) : Fractional R where
  n := L.n + x * L.a
  d := L.d + x * L.b
  a := L.a
  b := L.b
  etale := by convert L.etale using 1; ring

def reciprocal : Fractional R where
  n := L.d
  d := L.n
  a := L.b
  b := L.a
  etale := by convert L.etale.neg using 1; ring

theorem translate_maps (h : L.Maps x q) : (L.translate x).Maps 0 q := by
  simpa only [Maps,translate,zero_mul,add_zero] using! h

theorem den_unit (h : L.Maps 0 q) : IsUnit L.d := by
  simp only [Maps,zero_mul,add_zero] at h
  have e : (L.a - q * L.b) * L.d = L.a * L.d - L.n * L.b := by rw [← h]; ring
  exact isUnit_of_mul_isUnit_right (e.symm ▸ L.etale)

theorem scale (h : L.Jets q v t) (s : R) : L.Jets q (v * s) (t * s) := by
  obtain ⟨u,e⟩ := L.jets_iff.mp h
  exact L.jets_iff.mpr ⟨u,by linear_combination s * e⟩

end Fractional

namespace Marked
variable (M : Marked m)

def gauge (A : Distance m) : Fractional ℂ where
  n := -M.x A.a * M.w A.b
  d := -M.point none * (M.x A.b - M.x A.a)
  a := M.w A.b
  b := M.x A.b - M.x A.a
  etale := by
    convert ((M.w_unit A.b).mul (M.gap_unit A.ne)).mul (M.w_unit A.a) using 1
    unfold w
    ring

theorem gauge_maps (A : Distance m) (k : Fin m) :
    (M.gauge A).Maps (M.x k) (M.ratios.read A.a k A.b) := by
  have l := M.read_eq A.ne k
  simp only [Fractional.Maps,gauge,w] at l ⊢
  linear_combination l

def chartAt (z : Option (Fin m)) : Fractional ℂ :=
  z.elim ((M.gauge (M.basis none)).reciprocal.translate (M.point none))
    (fun k => (M.gauge (M.basis (some k))).translate (M.x k))

theorem chart_maps (z : Option (Fin m)) : (M.chartAt z).Maps 0 (M.evalAt M.ratios z) := by
  rcases z with _|k
  · apply Fractional.translate_maps
    simp only [evalAt,Option.elim_none,gauge,Fractional.reciprocal,Fractional.Maps]
    ring
  · exact Fractional.translate_maps _ (M.gauge_maps _ _)

end Marked

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
