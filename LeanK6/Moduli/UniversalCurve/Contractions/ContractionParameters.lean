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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionNear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {K : Type} [Field K] {m : ℕ} {P : Patch m K} {q : P.Needle} {D : Distance m}

namespace Patch

structure Parameters (P : Patch m K) (q : P.Needle) (D : Distance m) where
  median : Median P q (RingHom.id K)
  left : ∀ c, median.u (algebraMap K P.U c) = algebraMap K median.cover.U c
  right : ∀ c, median.v (algebraMap K P.V c) = algebraMap K median.cover.V c
  label : Option (Fin m) → median.Point
  attached : ∀ i, median.reaches i (label i)
  first : label D.b ≠ label D.a
  second : label D.b ≠ label none
  third : label D.a ≠ label none

namespace Parameters

variable (L : Parameters P q D)

abbrev Point := Evaluation K L.median.cover.U L.median.cover.V

def includePoint : L.Point → Evaluation K P.U P.V
  | .inl j => .inl (j.comp { __ := L.median.u, commutes' := L.left })
  | .inr j => .inr (j.comp { __ := L.median.v, commutes' := L.right })

def localCoordinate : L.Point → Homogeneous K
  | .inl j => ⟨1,j L.median.x,isCoprime_one_left⟩
  | .inr j => .affine (j L.median.y)

theorem separate {i j : Option (Fin m)} (h : L.label i ≠ L.label j) :
    IsUnit (L.label i L.median.y - L.label j L.median.y) := by
  obtain ⟨g,hg⟩ := L.median.away
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => h (hg.point_ext e)))

def chart : Chart K D where
  val i := L.label i L.median.y
  unit₀ := L.separate L.first
  unit₁ := L.separate L.second
  unit₂ := L.separate L.third

def position (x : L.Point) : PLine K := PLine.mk (L.chart.normalize.act (L.localCoordinate x))

include L in
theorem admissible : P.admissible D q := by
  have eq := q.pencil_pole P.acyclic
  exact ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
      (L.median.distinct (L.attached _) (L.attached _) L.first _ eq)),
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
      (L.median.distinct (L.attached _) (L.attached _) L.second _ eq)),
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
      (L.median.distinct (L.attached _) (L.attached _) L.third _ eq))⟩

end Parameters

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
