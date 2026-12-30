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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Unit
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Rep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Cups and caps for an elementary positive word and its negative -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)
variable (hs : Function.Involutive (antipode K (A:=J)))

theorem mate_up :
    mate T P P hs (up K X * (singleton K)ᵀ) =
      P T.twist ⊗ₖ (1 : Matrix Unit Unit K) := by
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  change (flipOut T P P hs * (up K X * (singleton K)ᵀ)) (y,x) ((),()) = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,flipOut_eq,up,down,singleton,shift,
    Matrix.one_apply,mul_ite]
  simp only [cross_entry,Crossing.twist,map_sum,map_mul,Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_comm

theorem mate_down :
    mate T (unit K J) (unit K J) hs (singleton K * down K X) =
      (1 : Matrix (Unit × X) (Unit × X) K) := by
  rw [mate,dunit,crossing_unit]
  ext ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
  simp [rotate,Matrix.mul_apply,Fintype.sum_prod_type,singleton,down,shift,Matrix.one_apply,eq_comm]

theorem cup_neg :
    crossing (dual P) P T * up K X =
      (P T.curl ⊗ₖ (1 : Matrix X X K)) * up K X := by
  ext ⟨x,y⟩ u
  simp [Matrix.mul_apply,Fintype.sum_prod_type,up,down,Matrix.one_apply,mul_ite]
  simp only [cross_entry,dual_apply,Matrix.transpose_apply,Crossing.curl,
    map_sum,map_mul,Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_comm

theorem cap_neg :
    down K X * flipOut T P P hs =
      down K X * (P (T.reverse hs).curl ⊗ₖ (1 : Matrix X X K)) := by
  ext u ⟨x,y⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,flipOut_eq,down,Matrix.one_apply,ite_mul,mul_ite]
  exact congrArg (fun M => M y x) (curl_close T P hs)

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # A positive atom with the displayed matrix dual -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
open Pos Sector
namespace Grid
variable {ρ T} {hs : Function.Involutive (antipode K (A:=J))}
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (A : Grid ρ T hs X) (B : Grid ρ T hs Y) (C : Grid ρ T hs Z) (D : Grid ρ T hs W)
variable [CharZero K] [∀ i, NeZero (d i)]


structure Duality (A B : Grid ρ T hs X) : Prop where
  up : (empty T ρ hs).Map (A.tensor B) (Rep.up K X)
  down : (A.tensor B).Map (empty T ρ hs) (Rep.down K X)
  up' : (empty T ρ hs).Map (B.tensor A) (Rep.up K X)
  down' : (B.tensor A).Map (empty T ρ hs) (Rep.down K X)

theorem Duality.swap {A B : Grid ρ T hs X} (h : A.Duality B) : B.Duality A :=
  ⟨h.up',h.down',h.up,h.down⟩

variable (ρ T hs)
include hs in
theorem twistPos (x : Pos n) :
    Positive ρ T (x:=x) (y:=x) (act ρ x T.twist) := by
  rw [Crossing.twist,← T.antipode_reverse_curl hs,(T.reverse hs).antipode_curl ρ hs,
    ← Rep.curl_close T (act ρ x) hs]
  exact (Plain.over x x).pos.close

theorem pm_up (x : Pos n) :
    (empty T ρ hs).Map (single T ρ hs ⟨x,x⟩) (Rep.up K (V d x)) := by
  intro i j
  change Good ρ T hs (x:=1) (y:=⟨x,x⟩) ((1 : Matrix (V d x × V d x) (V d x × V d x) K) * Rep.up K (V d x) * (empty T ρ hs).embed i)
  rw [Matrix.one_mul,empty_embed]
  apply Good.one
  change Positive ρ T (x:=x*1) (y:=x*1)
    (Rep.mate T (act ρ x) (act ρ x) hs (Rep.up K (V d x) * (Rep.singleton K)ᵀ))
  rw [Rep.mate_up]
  exact (twistPos T ρ hs x).pad 1

theorem pm_down (x : Pos n) :
    (single T ρ hs ⟨x,x⟩).Map (empty T ρ hs) (Rep.down K (V d x)) := by
  intro i j
  change Good ρ T hs (x:=⟨x,x⟩) (y:=1) ((empty T ρ hs).read j * Rep.down K (V d x) * (1 : Matrix (V d x × V d x) (V d x × V d x) K))
  rw [Matrix.mul_one,empty_read]
  apply Good.one
  change Positive ρ T (x:=1*x) (y:=1*x) (Rep.mate T (Rep.unit K J) (Rep.unit K J) hs
    (Rep.singleton K * Rep.down K (V d x)))
  rw [Rep.mate_down]
  exact (Plain.id (1*x)).pos

theorem mp_up (x : Pos n) :
    (empty T ρ hs).Map ((minus T ρ hs x).tensor (plus T ρ hs x)) (Rep.up K (V d x)) := by
  have hp := (pm_up T ρ hs x).trans (pm T ρ hs x x).2
  rw [Matrix.one_mul] at hp
  have h := hp.trans ((posMap T ρ hs (Positive.curl T ρ hs x)).tensorRight (minus T ρ hs x))
  have h1 := h.trans (pm T ρ hs x x).1
  rw [Matrix.one_mul,← Rep.cup_neg] at h1
  have hh := h1.trans (mp T ρ hs x x).2
  rw [Rep.flipOut,← Matrix.mul_assoc,Rep.cross_inverse,Matrix.one_mul] at hh
  exact hh

theorem mp_down (x : Pos n) :
    ((minus T ρ hs x).tensor (plus T ρ hs x)).Map (empty T ρ hs) (Rep.down K (V d x)) := by
  have hp := (pm T ρ hs x x).1.trans (pm_down T ρ hs x)
  rw [Matrix.mul_one] at hp
  have hh : Positive ρ T (x:=x) (y:=x) (act ρ x (T.reverse hs).curl) := by
    rw [← Rep.curl_close T (act ρ x) hs]
    exact (Plain.over x x).pos.close
  have h := ((posMap T ρ hs hh).tensorRight (minus T ρ hs x)).trans hp
  have h1 := (pm T ρ hs x x).2.trans h
  rw [Matrix.mul_one,← Rep.cap_neg] at h1
  have h2 := (mp T ρ hs x x).1.trans h1
  rw [Rep.flipOut,Matrix.mul_assoc,Rep.cross_inverse,Matrix.mul_one] at h2
  exact h2

theorem bare (x : Pos n) : (plus T ρ hs x).Duality (minus T ρ hs x) := by
  refine ⟨?_,?_,mp_up T ρ hs x,mp_down T ρ hs x⟩
  · have h := (pm_up T ρ hs x).trans (pm T ρ hs x x).2
    rw [Matrix.one_mul] at h; exact h
  · have h := (pm T ρ hs x x).1.trans (pm_down T ρ hs x)
    rw [Matrix.mul_one] at h; exact h

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Matrix coefficients of the chosen basis of intertwiners and its retraction. -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)
variable (L : Integral K J) (hs : Function.Involutive (antipode K (A:=J)))
  {m : ℕ} (β : Basis (Fin m) K (Maps P Q))

def vector (f : Maps P Q) : Matrix (X × Y) Unit K := column f.val
def columns : Matrix (X × Y) (Fin m) K :=
  Matrix.of fun z i => (β i).val z.2 z.1

theorem columns_apply (z : X × Y) (i : Fin m) : columns P Q β z i = (β i).val z.2 z.1 := rfl

include hs in
theorem proj_fixed (f : Maps P Q) : cable P Q L.e * vector P Q f = vector P Q f := by
  have hv := (bend_iff P Q hs f.val).mpr f.property L.e
  rwa [unit_apply,L.eps,one_smul,Matrix.mul_one] at hv

def projection (z : X × Y) : Maps P Q := by
  let F : Matrix (X × Y) Unit K := Matrix.of fun t _ => cable P Q L.e t z
  refine ⟨column.symm F,(bend_iff P Q hs _).mp ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  intro g
  rw [unit_apply,Matrix.mul_smul,Matrix.mul_one]
  ext t u
  change (cable P Q g * cable P Q L.e) t z = (ε g • cable P Q L.e) t z
  rw [← map_mul,L.left,map_smul]

theorem projection_apply (z : X × Y) (x : X) (y : Y) :
    (projection P Q L hs z).val y x = cable P Q L.e (x,y) z := rfl

def rows : Matrix (Fin m) (X × Y) K :=
  Matrix.of fun i z => β.repr (projection P Q L hs z) i

theorem columns_rows : columns P Q β * rows P Q L hs β = cable P Q L.e := by
  ext ⟨x,y⟩ z
  rw [Matrix.mul_apply,← projection_apply P Q L hs]
  have h := congrArg (fun f : Maps P Q => f.val y x) (β.sum_repr (projection P Q L hs z))
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,mul_comm,columns,rows,Matrix.of_apply] using h

theorem projection_reconstruct (f : Maps P Q) :
    ∑ z : X × Y, f.val z.2 z.1 • projection P Q L hs z = f := by
  apply Subtype.ext
  ext y x
  have h := congrArg (fun M => M (x,y) ()) (proj_fixed P Q L hs f)
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,mul_comm,projection_apply,Matrix.mul_apply,vector,column_apply]
    using h

theorem rows_vector (f : Maps P Q) (i : Fin m) :
    (rows P Q L hs β * vector P Q f) i () = β.repr f i := by
  have h := congrArg (fun z : Maps P Q => β.repr z i) (projection_reconstruct P Q L hs f)
  simpa only [map_sum,map_smul,sum_apply,Finsupp.smul_apply,smul_eq_mul,
    Matrix.mul_apply,rows,Matrix.of_apply,vector,column_apply,mul_comm] using h

theorem rows_columns : rows P Q L hs β * columns P Q β = 1 := by
  ext i j
  change (rows P Q L hs β * vector P Q (β j)) i () = _
  rw [rows_vector,β.repr_self,Finsupp.single_apply,Matrix.one_apply]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Trace cups and caps, before restriction to invariant vectors. -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)
variable (L : Integral K J) (hs : Function.Involutive (antipode K (A:=J)))
  {m : ℕ} (β : Basis (Fin m) K (Maps P Q))

def traceOut (K : Type*) [Field K] (X Y : Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] : Matrix Unit ((X × Y) × (Y × X)) K :=
  down K (X × Y) * (1 ⊗ₖ shift K (Equiv.prodComm Y X))
def traceIn (K : Type*) [Field K] (X Y : Type) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] : Matrix ((Y × X) × (X × Y)) Unit K :=
  (shift K (Equiv.prodComm X Y) ⊗ₖ 1) * up K (X × Y)

include hs in
theorem switch :
    Hom (dual (cable P Q)) (cable Q P) (shift K (Equiv.prodComm X Y)) := by
  simpa only [cable,double P hs] using reverse (dual P) Q

include hs in
theorem trace_out : Hom (pair (cable P Q) (cable Q P)) (unit K J) (traceOut K X Y) :=
  comp _ (pair (cable P Q) (dual (cable P Q))) _
    (tensor_map _ _ _ _ (identity _) (invert _ _ _ (switch P Q hs))) (cap _ hs)
include hs in
theorem trace_in : Hom (unit K J) (pair (cable Q P) (cable P Q)) (traceIn K X Y) :=
  comp _ (pair (dual (cable P Q)) (cable P Q)) _ (cup _ hs)
    (tensor_map _ _ _ _ (switch P Q hs) (identity _))

theorem traceOut_entry (z : X × Y) (w : Y × X) :
    traceOut K X Y () (z,w) = shift K (Equiv.prodComm Y X) z w := by
  simp [traceOut,down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem traceIn_entry (z : X × Y) (w : Y × X) :
    traceIn K X Y (w,z) () = shift K (Equiv.prodComm X Y) w z := by
  simp [traceIn,up,down,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem traceOut_eval (A : Matrix (X × Y) Z K) (B : Matrix (Y × X) W K) (i : Z) (j : W) :
    (traceOut K X Y * (A ⊗ₖ B)) () (i,j) =
      (Aᵀ * shift K (Equiv.prodComm Y X) * B) i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Matrix.kronecker_apply,
    Matrix.transpose_apply,traceOut_entry,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr; intro w
  apply Fintype.sum_congr; intro z
  ring

theorem traceIn_eval (A : Matrix Z (Y × X) K) (B : Matrix W (X × Y) K) (i : Z) (j : W) :
    ((A ⊗ₖ B) * traceIn K X Y) (i,j) () =
      (A * shift K (Equiv.prodComm X Y) * Bᵀ) i j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Matrix.kronecker_apply,
    Matrix.transpose_apply,traceIn_entry,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr; intro w
  apply Fintype.sum_congr; intro z
  ring

variable {r : ℕ} (γ : Basis (Fin r) K (Maps Q P))

def gram : Matrix (Fin m) (Fin r) K :=
  Matrix.of fun i j => Matrix.trace ((β i).val * (γ j).val)
def cogram : Matrix (Fin r) (Fin m) K :=
  rows Q P L hs γ * shift K (Equiv.prodComm X Y) * (rows P Q L hs β)ᵀ

theorem gram_eq : gram P Q β γ =
    (columns P Q β)ᵀ * shift K (Equiv.prodComm Y X) * columns Q P γ := by
  ext i j
  simp only [gram,Matrix.of_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply,columns_apply,Fintype.sum_prod_type,shift,Equiv.prodComm_apply]
  simp [Prod.swap,Prod.mk.injEq,ite_and]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Tensor products of cups and caps -/
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500
namespace LeanK6.IntegralTensors.RegularMeridian
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField (SplitAlg BlockIx splitBasis)
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.TraceBounds.AntipodeTrace LeanK6.RegularTrace
variable {K J : Type*} [Field K] [Ring J] [HopfAlgebra K J]
variable (T : Crossing K J)
local notation "S" => antipode K (A:=J)
local notation "ε" => counit (R:=K) (A:=J)
open scoped Kronecker Matrix
namespace Rep
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (R : J →ₐ[K] Matrix Z Z K) (U : J →ₐ[K] Matrix W W K)

def plant (K : Type*) [Field K] (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Matrix ((X × Y) × (Y × Z)) (X × Z) K :=
  shift K (Equiv.prodAssoc X Y (Y × Z)).symm * (1 ⊗ₖ expand K Y Z)

theorem plant_entry (x d : X) (a b : Y) (c z : Z) :
    plant K X Y Z ((d,a),b,c) (x,z) =
      (if d=x then 1 else 0) * ((if a=b then 1 else 0) * (if c=z then 1 else 0)) := by
  rw [plant,shift_mul]
  simp [expand_entry,Matrix.one_apply]

theorem trace_eat : traceOut K X Y = down K X * eat K X Y X := by
  ext ⟨⟩ ⟨⟨x,y⟩,z,w⟩
  rw [traceOut_entry]
  simp [shift,down,Matrix.mul_apply,Fintype.sum_prod_type,eat_entry,Matrix.one_apply,
    ite_mul,mul_ite,ite_and] <;> split_ifs <;> simp_all

theorem trace_plant : traceIn K Y X = plant K X Y X * up K X := by
  ext ⟨⟨x,y⟩,z,w⟩ ⟨⟩
  rw [traceIn_entry]
  simp [shift,up,down,Matrix.mul_apply,Fintype.sum_prod_type,plant_entry,Matrix.one_apply,
    ite_mul,mul_ite,ite_and] <;> split_ifs <;> simp_all

theorem trace_up :
    (1 ⊗ₖ shift K (Equiv.prodComm Y X)) * traceIn K Y X = up K (X × Y) := by
  ext ⟨⟨x,y⟩,z,w⟩ ⟨⟩
  have he : (1 : Matrix (X × Y) (X × Y) K) = shift K (Equiv.refl _) := by
    ext p q; simp [shift,Matrix.one_apply]
  rw [he,← shift_prod,shift_mul,traceIn_entry]
  simp [shift,up,down,Matrix.one_apply]

theorem trace_down :
    traceOut K Y X * (shift K (Equiv.prodComm X Y) ⊗ₖ 1) = down K (X × Y) := by
  ext ⟨⟩ ⟨⟨x,y⟩,z,w⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,traceOut_entry,shift,down,ite_mul,mul_ite,ite_and] <;>
    split_ifs <;> simp_all

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end
