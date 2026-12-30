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

public import LeanK6.Rigidity.StableArcs.ArcJet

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


namespace Family
variable {P : Pattern m} (X : Family P R)

def speed (k : Fin m) := if P.near k then X.δ else 1

theorem velocity (k : Fin m) (A : Distance m)
    (e : P.near k ↔ P.near A.a ∧ P.near A.b) :
    X.pair A.a k A.b * X.speed k = X.pos k - X.pos A.a := by
  by_cases h : P.near k
  · obtain ⟨u,v⟩ := e.mp h
    rw [speed,ite_eq_left h,X.pair_inside u h v,X.relation _ h,X.relation _ u,sub_mul]
  · rw [speed,ite_eq_right h,mul_one,X.pair_outside (fun l => h l.2.1)]

def finiteChart (k : Fin m) (A : Distance m)
    (e : P.near k ↔ P.near A.a ∧ P.near A.b) : Fractional R where
  n := X.pair A.a k A.b * X.w A.b
  d := X.gap A.a A.b * X.w k
  a := X.w A.b
  b := X.gap A.a A.b * X.speed k
  etale := by
    have l := X.velocity k A e
    convert ((X.finite A.b).mul (X.gap_unit A.ne)).mul (X.finite A.a) using 1
    unfold w
    linear_combination - (X.pos A.b - X.pole) * X.gap A.a A.b * l

def polarChart : Fractional R where
  n := 0
  d := -X.w (P.basis none).a * X.w (P.basis none).b
  a := X.gap (P.basis none).a (P.basis none).b
  b := X.w (P.basis none).b
  etale := by
    rw [zero_mul,sub_zero]
    exact (X.gap_unit (P.basis none).ne).mul ((X.finite _).neg.mul (X.finite _))

def chartAt (z : Option (Fin m)) : Fractional R :=
  z.elim X.polarChart (fun k => X.finiteChart k (P.basis (some k)) (P.basis_near k))

def evalAt (d : Ratios.Data m R) (z : Option (Fin m)) : R :=
  z.elim 0 (fun k => d.read (P.basis (some k)).a k (P.basis (some k)).b)

theorem chart_unit (z : Option (Fin m)) : IsUnit (X.chartAt z).d := by
  rcases z with _|k
  · exact (X.finite _).neg.mul (X.finite _)
  · exact (X.gap_unit (P.basis (some k)).ne).mul (X.finite k)

theorem chart_maps (z : Option (Fin m)) :
    (X.chartAt z).Maps 0 (evalAt (P := P) X.ratios z) := by
  simp only [Fractional.Maps,zero_mul,add_zero]
  rcases z with _|k
  · exact zero_mul _
  · exact X.read_eq (P.basis (some k)).ne (fun h g => (P.basis_near k).mpr ⟨h,g⟩)

def gauge : Fractional R where
  n := -X.pos P.u * X.w P.b
  d := -X.pole * X.gap P.u P.b
  a := X.w P.b
  b := X.gap P.u P.b
  etale := by
    have e : P.u ≠ P.b := fun g => P.far (g ▸ P.left)
    convert ((X.finite P.b).mul (X.gap_unit e)).mul (X.finite P.u) using 1
    unfold w
    ring

theorem gauge_maps (k : Fin m) :
    X.gauge.Maps (X.pos k) (X.ratios.read P.u k P.b) := by
  have e : P.u ≠ P.b := fun g => P.far (g ▸ P.left)
  have l := X.read_eq (k := k) e (fun _ h => (P.far h).elim)
  rw [X.pair_outside (fun h => P.far h.2.2)] at l
  simp only [Fractional.Maps,gauge,w] at l ⊢
  linear_combination l

end Family

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
