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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Cross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Tensoring columns and rows without changing their framings (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

def tall (u : Matrix X Unit K) (w : Matrix Y Unit K) : Matrix (X × Y) Unit K :=
  Matrix.of fun p _ => u p.1 () * w p.2 ()

def wide (u : Matrix Unit X K) (w : Matrix Unit Y K) : Matrix Unit (X × Y) K :=
  Matrix.of fun _ p => u () p.1 * w () p.2

section Columns
variable (u : Matrix X Unit K) (v : Matrix Y Unit K) (w : Matrix Z Unit K)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem tall_eq :
    tall u v = (u ⊗ₖ v) * Rep.shift K (Equiv.punitProd Unit).symm := by
  ext i j
  rw [Rep.mul_shift]
  rfl

theorem tall_mul (A : Matrix Z X K) (B : Matrix W Y K) :
    (A ⊗ₖ B) * tall u v = tall (A*u) (B*v) := by
  rw [tall_eq,tall_eq,← Matrix.mul_assoc,Matrix.mul_kronecker_mul]

theorem tall_assoc :
    Rep.shift K (Equiv.prodAssoc X Y Z) * tall (tall u v) w = tall u (tall v w) := by
  ext ⟨x,y,z⟩ i
  rw [Rep.shift_mul]
  exact mul_assoc _ _ _

theorem tall_assoc' :
    Rep.shift K (Equiv.prodAssoc X Y Z).symm * tall u (tall v w) = tall (tall u v) w := by
  rw [← tall_assoc,← Matrix.mul_assoc,Rep.shift_shift,Matrix.one_mul]

theorem tall_left : Rep.shift K (Equiv.punitProd X) * tall 1 u = u := by
  ext x i
  rw [Rep.shift_mul]
  exact one_mul _

theorem tall_left' : Rep.shift K (Equiv.punitProd X).symm * u = tall 1 u := by
  ext ⟨i,x⟩ j
  rw [Rep.shift_mul]
  exact (one_mul _).symm

theorem tall_right : Rep.shift K (Equiv.prodPUnit X) * tall u 1 = u := by
  ext x i
  rw [Rep.shift_mul]
  exact mul_one _

theorem tall_hom {P : J →ₐ[K] Matrix X X K} {Q : J →ₐ[K] Matrix Y Y K}
    (hu : Rep.Hom (Rep.unit K J) P u) (hv : Rep.Hom (Rep.unit K J) Q v) :
    Rep.Hom (Rep.unit K J) (Rep.pair P Q) (tall u v) := by
  rw [tall_eq]
  exact Rep.comp _ _ _ (Rep.invert _ _ _ (Rep.left (Rep.unit K J)))
    (Rep.tensor_map _ _ _ _ hu hv)

theorem tall_cross (T : Crossing K J) {P : J →ₐ[K] Matrix X X K}
    {Q : J →ₐ[K] Matrix Y Y K} (hu : Rep.Hom (Rep.unit K J) P u)
    (hv : Rep.Hom (Rep.unit K J) Q v) :
    Rep.crossing P Q T * tall u v = tall v u := by
  rw [tall_eq,← Matrix.mul_assoc,Rep.natural T _ _ _ _ hu hv,Rep.crossing_unit,
    Matrix.mul_assoc]
  ext ⟨y,x⟩ i
  rw [show Rep.shift K (Equiv.prodComm Unit Unit) = 1 from by
    apply Matrix.ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    rfl,Matrix.one_mul,Rep.mul_shift]
  rfl

end Columns

section Rows
variable (u : Matrix Unit X K) (v : Matrix Unit Y K) (w : Matrix Unit Z K)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem wide_eq :
    wide u v = Rep.shift K (Equiv.punitProd Unit) * (u ⊗ₖ v) := by
  ext i j
  rw [Rep.shift_mul]
  rfl

theorem wide_mul (A : Matrix X Z K) (B : Matrix Y W K) :
    wide u v * (A ⊗ₖ B) = wide (u*A) (v*B) := by
  rw [wide_eq,wide_eq,Matrix.mul_assoc,Matrix.mul_kronecker_mul]

theorem wide_assoc :
    wide u (wide v w) * Rep.shift K (Equiv.prodAssoc X Y Z) = wide (wide u v) w := by
  ext i ⟨⟨x,y⟩,z⟩
  rw [Rep.mul_shift]
  exact (mul_assoc _ _ _).symm

theorem wide_assoc' :
    wide (wide u v) w * Rep.shift K (Equiv.prodAssoc X Y Z).symm = wide u (wide v w) := by
  ext i ⟨x,y,z⟩
  rw [Rep.mul_shift]
  exact mul_assoc _ _ _

theorem wide_left : u * Rep.shift K (Equiv.punitProd X) = wide 1 u := by
  ext i ⟨j,x⟩
  rw [Rep.mul_shift]
  exact (one_mul _).symm

theorem wide_left' : wide 1 u * Rep.shift K (Equiv.punitProd X).symm = u := by
  ext i x
  rw [Rep.mul_shift]
  exact one_mul _

theorem wide_right' : wide u 1 * Rep.shift K (Equiv.prodPUnit X).symm = u := by
  ext i x
  rw [Rep.mul_shift]
  exact mul_one _

theorem wide_hom {P : J →ₐ[K] Matrix X X K} {Q : J →ₐ[K] Matrix Y Y K}
    (hu : Rep.Hom P (Rep.unit K J) u) (hv : Rep.Hom Q (Rep.unit K J) v) :
    Rep.Hom (Rep.pair P Q) (Rep.unit K J) (wide u v) := by
  rw [wide_eq]
  exact Rep.comp _ _ _ (Rep.tensor_map _ _ _ _ hu hv) (Rep.left _)

theorem wide_cross (T : Crossing K J) {P : J →ₐ[K] Matrix X X K}
    {Q : J →ₐ[K] Matrix Y Y K} (hu : Rep.Hom P (Rep.unit K J) u)
    (hv : Rep.Hom Q (Rep.unit K J) v) :
    wide v u * Rep.crossing P Q T = wide u v := by
  rw [wide_eq,Matrix.mul_assoc,← Rep.natural T _ _ _ _ hu hv,Rep.crossing_unit]
  rw [show Rep.shift K (Equiv.prodComm Unit Unit) = 1 from by
    apply Matrix.ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    rfl,Matrix.one_mul,← wide_eq]

end Rows

theorem outer_pair (u : Matrix X Unit K) (v : Matrix Y Unit K)
    (c : Matrix Unit X K) (d : Matrix Unit Y K) :
    tall u v * wide c d = (u*c) ⊗ₖ (v*d) := by
  rw [tall_eq,wide_eq,Matrix.mul_assoc,← Matrix.mul_assoc
    (Rep.shift K (Equiv.punitProd Unit).symm),Rep.shift_shift,Matrix.one_mul,
    Matrix.mul_kronecker_mul]

end LeanK6.Ribbon
