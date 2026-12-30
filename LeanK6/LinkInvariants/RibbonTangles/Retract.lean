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

public import LeanK6.LinkInvariants.RibbonTangles.Pack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Retraction of an invariant column along a cable (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- After fixing all other positions, the first side supplies a column on
the joining cable. -/
def squeeze (v : Matrix Unit X K) (D : Matrix (X × Y) Unit K) : Matrix Y Unit K :=
  Rep.shift K (Equiv.punitProd Y) * ((v ⊗ₖ (1 : Matrix Y Y K)) * D)

theorem squeeze_entry (v : Matrix Unit X K) (D : Matrix (X × Y) Unit K) (y : Y) :
    squeeze v D y () = ∑ x, v () x * D (x,y) () := by
  rw [squeeze,Rep.shift_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.kronecker_apply,Matrix.one_apply,mul_ite,ite_mul]

theorem squeeze_hom {P : J →ₐ[K] Matrix X X K} {Q : J →ₐ[K] Matrix Y Y K}
    {v : Matrix Unit X K} {D : Matrix (X × Y) Unit K}
    (hv : Rep.Hom P (Rep.unit K J) v)
    (hD : Rep.Hom (Rep.unit K J) (Rep.pair P Q) D) :
    Rep.Hom (Rep.unit K J) Q (squeeze v D) :=
  Rep.comp _ _ _ (Rep.comp _ _ _ hD (Rep.tensor_map _ _ _ _ hv (Rep.identity Q))) (Rep.left Q)

theorem squeeze_test (v : Matrix Unit X K) (D : Matrix (X × Y) Unit K)
    (d : Matrix Unit Y K) : d * squeeze v D = wide v d * D := by
  rw [squeeze,← Matrix.mul_assoc,← Matrix.mul_assoc,wide_left,wide_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem squeeze_value (v : Matrix Unit X K) (M : Matrix Unit (Y × Z) K)
    (D : Matrix (X × Y) Unit K) (w : Matrix Z Unit K) :
    (wide v M * Rep.shift K (Equiv.prodAssoc X Y Z) * tall D w) () () =
      (M * tall (squeeze v D) w) () () := by
  conv_lhs =>
    rw [Matrix.mul_apply]
    enter [2,i]
    rw [Rep.mul_shift]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,wide,tall,Matrix.of_apply,Equiv.prodAssoc_apply,
    squeeze_entry,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,y]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun x _ => ?_
  ring

theorem tall_sum [Fintype I] (a : I → K) (f : I → Matrix X Unit K) (w : Matrix Y Unit K) :
    tall (∑ i, a i • f i) w = ∑ i, a i • tall (f i) w := by
  ext p q
  simp only [tall,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,mul_assoc]

namespace Cable
variable {m : ℕ} {L : Integral K J} (C : Cable ρ T hs L m)

theorem resolve (u : Matrix C.X.V Unit K) (hu : Rep.Hom (Rep.unit K J) C.X.P u) :
    u = ∑ i, (C.row i * u) () () • C.col i := by
  have h := hu L.e
  rw [Rep.unit_apply,L.eps,one_smul,Matrix.mul_one] at h
  calc
    _ = C.X.P L.e * u := h.symm
    _ = _ := by
      rw [← C.project,Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc]
      ext x j
      rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.smul_apply,smul_eq_mul]
      exact mul_comm _ _

theorem retract (M : Matrix Unit (C.X.V × Y) K) (w : Matrix Y Unit K)
    (u : Matrix C.X.V Unit K) (hu : Rep.Hom (Rep.unit K J) C.X.P u) :
    (M * tall u w) () () =
      ∑ i, (C.row i * u) () () * (M * tall (C.col i) w) () () := by
  conv_lhs => rw [C.resolve u hu,tall_sum]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

end Cable
end LeanK6.Ribbon
