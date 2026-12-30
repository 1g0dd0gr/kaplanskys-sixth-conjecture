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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Slots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

theorem input_iff (p : Data.Moving d) (h : Input d i A) :
    IsUnit (inputTest p i A) ↔
      ∃ x : R, p.AffineAt A.a A.b (d.read A.a i A.b + x) ∧ InputOpen d i A x := by
  rw [inputTest,IsUnit.mul_iff,IsUnit.prod_iff,finite_iff _ A.ne]
  constructor
  · rintro ⟨⟨u,g⟩,l⟩
    let x := u - d.read A.a i A.b
    have a : p.AffineAt A.a A.b (d.read A.a i A.b + x) := by
      rwa [show d.read A.a i A.b + x = u by dsimp [x]; ring]
    refine ⟨x,a,?_⟩
    intro j e
    exact (gap_iff (h.coordinate p a e) e).mp (l ⟨j,e⟩ (mem_univ _))
  · rintro ⟨x,g,l⟩
    exact ⟨⟨_,g⟩,fun j _ => (gap_iff (h.coordinate p g j.property) j.property).mpr (l j.property)⟩

theorem output_iff (p : Data.Moving d) (h : Output d A) :
    IsUnit (outputTest p A) ↔ ∃ x : R, p.ReciprocalAt A.a A.b x ∧ OutputOpen d A x := by
  rw [outputTest,IsUnit.mul_iff,IsUnit.prod_iff,reciprocal_iff _ A.ne]
  constructor
  · rintro ⟨⟨x,g⟩,l⟩
    exact ⟨x,g,fun j => (wedge_iff g A.ne (h j)).mp (l j (mem_univ j))⟩
  · rintro ⟨x,g,l⟩
    exact ⟨⟨x,g⟩,fun j _ => (wedge_iff g A.ne (h j)).mpr (l j)⟩

theorem node_iff (p : Data.Moving d) (h : d.Fits T) (N : T.Node) :
    let C := Seam.ofTree h N
    IsUnit (nodeTest p N) ↔ ∃ x y : R,
      p.AffineAt C.i C.k x ∧ p.ReciprocalAt C.i C.j y ∧ Around C x y := by
  intro C
  change IsUnit ((p.den C.i C.k * p.num C.i C.j) *
    ((∏ k : {k : Fin m // k ∉ N.val.val}, gap p C.i k.val) *
      (∏ k ∈ N.val.val, wedge p C.i C.j k))) ↔ _
  rw [IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.prod_iff,IsUnit.prod_iff,
    finite_iff _ C.ik,reciprocal_iff _ C.ij]
  constructor
  · rintro ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,g,l⟩
    exact ⟨x,y,a,b,fun k z => (gap_iff (C.high_to_outer a z) (C.outside z)).mp
      (g ⟨k,z⟩ (mem_univ _)),fun k z => (wedge_iff b C.ij (C.lower z)).mp (l _ z)⟩
  · rintro ⟨x,y,a,b,g,l⟩
    exact ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,fun k _ =>
      (gap_iff (C.high_to_outer a k.property) (C.outside k.property)).mpr (g k.property),
      fun _ z => (wedge_iff b C.ij (C.lower z)).mpr (l z)⟩

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
