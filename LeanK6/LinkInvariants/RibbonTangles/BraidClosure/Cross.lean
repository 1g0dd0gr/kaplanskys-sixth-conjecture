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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Rep
public import LeanK6.ColoredSpheres.RibbonOperators.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-!
# Braiding and the oriented meridian formulas
-/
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

theorem exchange (z : J ⊗[K] J) :
    shift K (Equiv.prodComm X Y) * external P Q z =
    external Q P (TensorProduct.comm K J J z) * shift K (Equiv.prodComm X Y) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Matrix.mul_add,Matrix.add_mul,hx,hy]
  | tmul a b =>
    rw [TensorProduct.comm_tmul,external_apply,external_apply]
    ext ⟨y,x⟩ ⟨u,v⟩
    rw [shift_mul,mul_shift]
    exact mul_comm _ _

def crossing (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K)
    (T : Crossing K J) : Matrix (Y × X) (X × Y) K :=
  shift K (Equiv.prodComm X Y) * external P Q T.raw

theorem crosses : Hom (pair P Q) (pair Q P) (crossing P Q T) := by
  intro g
  unfold crossing
  rw [pair_eq,pair_eq,Matrix.mul_assoc,← map_mul,T.inter_raw,map_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,exchange]
  have h : TensorProduct.comm K J J (TensorProduct.comm K J J (comul g)) = comul g :=
    (TensorProduct.comm K J J).symm_apply_apply _
  rw [h]

theorem cross_square (B : Crossing K J) :
    crossing Q P B * crossing P Q T = external P Q (B.flip * T.raw) := by
  unfold crossing
  rw [exchange Q P, B.flip_raw,Matrix.mul_assoc,← Matrix.mul_assoc
    (shift K (Equiv.prodComm Y X)),show shift K (Equiv.prodComm Y X) *
      shift K (Equiv.prodComm X Y) = 1 from shift_shift (K:=K) (Equiv.prodComm X Y),Matrix.one_mul,map_mul]

theorem cross_inverse (hs : Function.Involutive S) :
    crossing Q P (T.reverse hs) * crossing P Q T = 1 := by
  rw [cross_square,T.reverse_flip hs,T.inv_mul,map_one]

theorem inverse_cross (hs : Function.Involutive S) :
    crossing Q P T * crossing P Q (T.reverse hs) = 1 := by
  rw [cross_square]
  let E := Algebra.TensorProduct.comm K J J
  have h := congrArg E T.mul_inv
  rw [map_mul,map_one,← T.reverse_flip hs] at h
  have h1 : E T.raw = T.flip := T.flip_raw
  have h2 : E (T.reverse hs).flip = (T.reverse hs).raw := by
    rw [← Crossing.flip_raw]
    exact (TensorProduct.comm K J J).symm_apply_apply _
  rw [h1,h2] at h
  rw [h,map_one]

theorem cross_terms :
    crossing P Q T = ∑ i, shift K (Equiv.prodComm X Y) * (P (T.l i) ⊗ₖ Q (T.r i)) := by
  simp only [crossing,Crossing.raw,map_sum,Matrix.mul_sum,external_apply]

theorem cross_entry (y : Y) (x u : X) (v : Y) :
    crossing P Q T (y,x) (u,v) = ∑ i, Q (T.r i) y v * P (T.l i) x u := by
  rw [cross_terms]
  simp only [Matrix.sum_apply,shift_mul,Matrix.kronecker_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem swap_natural (f : Matrix Y X K) (g : Matrix W Z K) :
    shift K (Equiv.prodComm Y W) * (f ⊗ₖ g) =
      (g ⊗ₖ f) * shift K (Equiv.prodComm X Z) := by
  ext ⟨w,y⟩ ⟨x,z⟩
  rw [shift_mul,mul_shift]
  exact mul_comm _ _

theorem natural {f : Matrix Y X K} {g : Matrix W Z K} (hf : Hom P Q f) (hg : Hom R U g) :
    crossing Q U T * (f ⊗ₖ g) = (g ⊗ₖ f) * crossing P R T := by
  rw [cross_terms,cross_terms,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,hf _,hg _,Matrix.mul_kronecker_mul,
    ← Matrix.mul_assoc,swap_natural,Matrix.mul_assoc]

def closeL (A : Matrix (X × Y) (X × Z) K) : Matrix Y Z K :=
  Matrix.of fun y z => ∑ x, A (x,y) (x,z)

theorem close_meridian {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)
    (i : Fin n) (A : J →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K)
    (hA : ∀ g, A g = e g i) :
    closeL (crossing P A T * crossing A P T) = P (T.drinfeld (character e i)) := by
  rw [cross_square,← Crossing.monodromy,T.monodromy_sum,T.drinfeld_apply]
  ext x y
  simp only [closeL,Matrix.of_apply,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,
    external_apply,Matrix.kronecker_apply,hA,character_apply,Matrix.trace,Matrix.diag_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-!
# Composition as a contraction of two Hom cables
-/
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

theorem crossing_unit :
    crossing (unit K J) Q T = shift K (Equiv.prodComm Unit Y) := by
  ext ⟨y,u⟩ ⟨v,z⟩
  have h := congrArg (fun j => Q j y z) T.counit_l
  simpa only [cross_entry,unit_apply,Matrix.smul_apply,Matrix.one_apply,
    shift,Equiv.prodComm_apply,Matrix.of_apply,Prod.mk.injEq,Subsingleton.elim u v,
    Prod.swap_prod_mk,one_mul,true_and,and_true,if_true,smul_eq_mul,mul_one,map_sum,map_smul,map_one,
    Matrix.sum_apply,mul_comm] using h

theorem crossing_fixed {f : Matrix X Unit K} (hf : Hom (unit K J) P f) :
    crossing P Q T * (f ⊗ₖ (1 : Matrix Y Y K)) = shift K (Equiv.prodComm X Y) * (f ⊗ₖ (1 : Matrix Y Y K)) := by
  rw [natural T (unit K J) P Q Q hf (identity Q),
    crossing_unit,swap_natural]

theorem crossing_column {f : Matrix X Unit K} (hf : Hom (unit K J) P f)
    (g : Matrix Y Unit K) :
    crossing P Q T * (f ⊗ₖ g) = shift K (Equiv.prodComm X Y) * (f ⊗ₖ g) := by
  have h := congrArg (fun M => M * ((1 : Matrix Unit Unit K) ⊗ₖ g))
    (crossing_fixed T P Q hf)
  simpa only [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] using h

def compress (K : Type*) [Field K] (Y Z : Type) [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] : Matrix Z (Y × Y × Z) K :=
  shift K (Equiv.punitProd Z) * (down K Y ⊗ₖ 1) * shift K (Equiv.prodAssoc Y Y Z).symm

def eat (K : Type*) [Field K] (X Y Z : Type)
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Matrix (X × Z) ((X × Y) × (Y × Z)) K :=
  (1 ⊗ₖ compress K Y Z) * shift K (Equiv.prodAssoc X Y (Y × Z))

def composeCables : Matrix (X × Z) ((Y × Z) × (X × Y)) K :=
  eat K X Y Z * crossing (cable Q R) (cable P Q) T

theorem compress_entry (a b : Y) (c z : Z) :
    compress K Y Z z (a,b,c) = (if a=b then 1 else 0) * (if z=c then 1 else 0) := by
  rw [compress,mul_shift,shift_mul]
  simp [down,Matrix.one_apply]

theorem eat_entry (x d : X) (a b : Y) (c z : Z) :
    eat K X Y Z (x,z) ((d,a),b,c) =
      (if x=d then 1 else 0) * ((if a=b then 1 else 0) * (if z=c then 1 else 0)) := by
  rw [eat,mul_shift]
  simp [compress_entry,Matrix.one_apply]

theorem eat_columns (f : Matrix Y X K) (g : Matrix Z Y K) :
    eat K X Y Z * (column f ⊗ₖ column g) =
      (column (g * f)).submatrix id (fun _ => ()) := by
  ext ⟨x,z⟩ u
  simp [Matrix.mul_apply,Fintype.sum_prod_type,eat_entry,column_apply,
    ite_mul,mul_ite,mul_comm]

variable (hs : Function.Involutive (antipode K (A:=J)))
include hs in
theorem eat_map : Hom (pair (cable P Q) (cable Q R)) (cable P R) (eat K X Y Z) := by
  have hc : Hom (pair Q (cable Q R)) R (compress K Y Z) := by
    apply comp _ (pair (pair Q (dual Q)) R)
    · exact invert _ _ _ (assoc Q (dual Q) R)
    exact comp _ (pair (unit K J) R) _ (tensor_map _ _ _ _ (cap Q hs) (identity R)) (left R)
  exact comp _ _ _ (assoc (dual P) Q (cable Q R)) (tensor_map _ _ _ _ (identity _) hc)

include hs in
theorem compose_map : Hom (pair (cable Q R) (cable P Q)) (cable P R) (composeCables T P Q R) :=
  comp _ _ _ (crosses T _ _) (eat_map P Q R hs)

include hs in
theorem compose_eval (g : Matrix Z Y K) (f : Matrix Y X K) (hg : Hom Q R g) :
    composeCables T P Q R * (column g ⊗ₖ column f) =
      (column (g * f)).submatrix id (fun _ => ()) := by
  rw [composeCables,Matrix.mul_assoc,crossing_column T _ _ ((bend_iff Q R hs g).mpr hg),
    swap_natural,← Matrix.mul_assoc,eat_columns]
  ext a b
  rw [mul_shift]
  rfl

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Left partial traces are intertwiners. -/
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

def expand (K : Type*) [Field K] (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] : Matrix (X × X × Y) Y K :=
  shift K (Equiv.prodAssoc X X Y) * (up K X ⊗ₖ 1) * shift K (Equiv.punitProd Y).symm

theorem expand_entry (a b : X) (c y : Y) :
    expand K X Y (a,b,c) y = (if a=b then 1 else 0) * (if c=y then 1 else 0) := by
  rw [expand,mul_shift,shift_mul]
  simp [up,down,Matrix.one_apply]

theorem expand_hom (hs : Function.Involutive S) :
    Hom Q (pair (dual P) (pair P Q)) (expand K X Y) := by
  apply comp _ (pair (unit K J) Q)
  · exact invert _ _ _ (left Q)
  exact comp _ (pair (pair (dual P) P) Q) _
    (tensor_map _ _ _ _ (cup P hs) (identity Q)) (assoc _ _ _)

theorem compress_hom :
    Hom (pair (dual P) (pair P Q)) Q (compress K X Y) := by
  apply comp _ (pair (pair (dual P) P) Q)
  · exact invert _ _ _ (assoc _ _ _)
  exact comp _ (pair (unit K J) Q) _ (tensor_map _ _ _ _ (capLeft P) (identity Q)) (left Q)

theorem close_eq (f : Matrix (X × Z) (X × Y) K) :
    closeL f = compress K X Z * ((1 : Matrix X X K) ⊗ₖ f) * expand K X Y := by
  ext i j
  simp [closeL,Matrix.mul_apply,Fintype.sum_prod_type,compress_entry,expand_entry,
    Matrix.one_apply,ite_mul,mul_ite]

theorem close_hom (hs : Function.Involutive S) {f : Matrix (X × Z) (X × Y) K}
    (hf : Hom (pair P Q) (pair P R) f) : Hom Q R (closeL f) := by
  rw [close_eq]
  exact comp _ _ _ (expand_hom P Q hs)
    (comp _ _ _ (tensor_map _ _ _ _ (identity (dual P)) hf) (compress_hom P R))

theorem close_total (f : Matrix (X × Y) (X × Y) K) :
    (closeL f).trace = f.trace := by
  simp only [closeL,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem close_one (A : Matrix Y Z K) :
    closeL ((1 : Matrix Unit Unit K) ⊗ₖ A) = A := by
  ext i j
  simp [closeL]

theorem close_pre (A : Matrix Z Y K) (B : Matrix (X × W) (X × Z) K) :
    closeL B * A = closeL (B * (1 ⊗ₖ A)) := by
  ext i j
  simp [closeL,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem close_post (A : Matrix (X × Z) (X × Y) K) (B : Matrix W Z K) :
    B * closeL A = closeL ((1 ⊗ₖ B) * A) := by
  ext i j
  simp [closeL,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem close_iter (f : Matrix (X × Y × W) (X × Y × Z) K) :
    closeL (closeL f) = closeL (shift K (Equiv.prodAssoc X Y W).symm * f *
      shift K (Equiv.prodAssoc X Y Z)) := by
  ext i j
  simp only [closeL,Matrix.of_apply,Fintype.sum_prod_type,mul_shift,shift_mul,
    Equiv.symm_symm,Equiv.prodAssoc_apply]
  exact Finset.sum_comm

theorem close_pad (A : Matrix (X × Z) (X × Y) K) :
    closeL A ⊗ₖ (1 : Matrix W W K) =
      closeL (shift K (Equiv.prodAssoc X Z W) * (A ⊗ₖ (1 : Matrix W W K)) *
        shift K (Equiv.prodAssoc X Y W).symm) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [closeL,mul_shift,shift_mul,Finset.sum_mul]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Tensoring maps by moving a whole invariant cable, then regrouping the dual legs. -/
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
theorem shift_trans (e : X ≃ Y) (f : Y ≃ Z) :
    shift K (e.trans f) = shift K f * shift K e := by
  ext z x
  rw [mul_shift]
  rfl

theorem shift_prod (e : X ≃ Y) (f : Z ≃ W) :
    shift K (e.prodCongr f) = shift K e ⊗ₖ shift K f := by
  ext ⟨y,w⟩ ⟨x,z⟩
  simp [shift,ite_and];split_ifs <;> rfl

theorem shift_right (e : X ≃ Y) :
    shift K (e.prodCongr (Equiv.refl Z)) = shift K e ⊗ₖ (1 : Matrix Z Z K) := by
  rw [shift_prod]
  ext z x
  simp [shift,Matrix.one_apply]

def pass (Z : Type) [Fintype Z] [DecidableEq Z] :
    Matrix ((Y × X) × Z) (X × Y × Z) K :=
  (crossing P Q T ⊗ₖ (1 : Matrix Z Z K)) * shift K (Equiv.prodAssoc X Y Z).symm

theorem pass_map : Hom (pair P (pair Q R)) (pair (pair Q P) R) (pass T P Q Z) :=
  comp _ _ _ (invert _ _ _ (assoc P Q R)) (tensor_map _ _ _ _ (crosses T P Q) (identity R))

theorem pass_fixed {f : Matrix X Unit K} (hf : Hom (unit K J) P f)
    (g : Matrix (Y × Z) Unit K) :
    pass T P Q Z * (f ⊗ₖ g) =
      shift K ((Equiv.prodComm X Y).prodCongr (Equiv.refl Z)) *
        (shift K (Equiv.prodAssoc X Y Z).symm * (f ⊗ₖ g)) := by
  have he :
      shift K (Equiv.prodAssoc X Y Z).symm * (f ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) K)) =
      ((f ⊗ₖ (1 : Matrix Y Y K)) ⊗ₖ (1 : Matrix Z Z K)) *
        shift K (Equiv.prodAssoc Unit Y Z).symm := by
    ext ⟨⟨x,y⟩,z⟩ ⟨u,w,t⟩
    rw [shift_mul,mul_shift]
    simp [Matrix.one_apply,ite_and];split_ifs <;> rfl
  have hv : pass T P Q Z * (f ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) K)) =
      shift K ((Equiv.prodComm X Y).prodCongr (Equiv.refl Z)) *
        (shift K (Equiv.prodAssoc X Y Z).symm * (f ⊗ₖ (1 : Matrix (Y × Z) (Y × Z) K))) := by
    rw [pass,Matrix.mul_assoc,shift_right,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,crossing_fixed T P Q hf]
  simpa only [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    using congrArg (fun M => M * ((1 : Matrix Unit Unit K) ⊗ₖ g)) hv

def regroup (X Y Z W : Type) : ((Z × X × Y) × W) ≃ (X × Z) × (Y × W) :=
  (((Equiv.prodAssoc Z X Y).symm.prodCongr (Equiv.refl W)).trans
    (Equiv.prodAssoc (Z × X) Y W)).trans
      ((Equiv.prodComm Z X).prodCongr (Equiv.refl (Y × W)))

def weave (_U : J →ₐ[K] Matrix W W K) : Matrix ((X × Z) × (Y × W)) ((X × Y) × (Z × W)) K :=
  shift K (regroup X Y Z W) * pass T (cable P Q) (dual R) W

theorem regroup_map :
    Hom (pair (pair (dual R) (cable P Q)) U) (cable (pair P R) (pair Q U))
      (shift K (regroup X Y Z W)) := by
  rw [regroup,shift_trans,shift_trans,shift_right,shift_right]
  exact comp _ _ _ (comp _ _ _
    (tensor_map _ _ _ _ (invert _ _ _ (assoc (dual R) (dual P) Q)) (identity _))
    (assoc _ _ _)) (tensor_map _ _ _ _ (invert _ _ _ (reverse P R)) (identity _))

theorem weave_map :
    Hom (pair (cable P Q) (cable R U)) (cable (pair P R) (pair Q U)) (weave T P Q R U) :=
  comp _ _ _ (pass_map T (cable P Q) (dual R) U) (regroup_map P Q R U)

theorem weave_eval (hs : Function.Involutive S)
    (f : Matrix Y X K) (g : Matrix W Z K) (hf : Hom P Q f) :
    weave T P Q R U * (column f ⊗ₖ column g) =
      (column (f ⊗ₖ g)).submatrix id (fun _ => ()) := by
  rw [weave,Matrix.mul_assoc,pass_fixed T _ _ ((bend_iff P Q hs f).mpr hf)]
  ext a b
  rw [shift_mul,shift_mul,shift_mul]
  rfl

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end
