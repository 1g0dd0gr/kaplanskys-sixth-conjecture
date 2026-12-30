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
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Single partially closed braid: closure under composition and tensor product -/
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
namespace Pos
open RibbonOperators LeanK6.PeriodMaps.InvariantIntegral

def Positive (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    {x y : Pos n} (a : Mat d K x y) : Prop :=
  ∃ (u : Pos n) (b : Mat d K (u*x) (u*y)), Plain ρ T b ∧ Rep.closeL b = a

variable {ρ T} {x y z w : Pos n} {a : Mat d K x y} {b : Mat d K y z}

theorem Plain.pos (ha : Plain ρ T a) : Positive ρ T a :=
  ⟨1,_,(Plain.id 1).prod ha,Rep.close_one a⟩

namespace Positive
theorem pre (ha : Plain ρ T a) (hb : Positive ρ T b) : Positive ρ T (b*a) := by
  obtain ⟨u,B,hB,rfl⟩ := hb
  exact ⟨u,_,((Plain.id u).prod ha).trans hB,(Rep.close_pre _ _).symm⟩

theorem post (ha : Positive ρ T a) (hb : Plain ρ T b) : Positive ρ T (b*a) := by
  obtain ⟨u,A,hA,rfl⟩ := ha
  exact ⟨u,_,hA.trans ((Plain.id u).prod hb),(Rep.close_post _ _).symm⟩

theorem close {a : Mat d K (z*x) (z*y)} (ha : Positive ρ T a) :
    Positive ρ T (x:=x) (y:=y) (Rep.closeL a) := by
  obtain ⟨u,A,hA,rfl⟩ := ha
  exact ⟨u*z,_,(Plain.assoc _ _ _).trans (hA.trans (Plain.assoc' _ _ _)),(Rep.close_iter A).symm⟩

theorem pad (ha : Positive ρ T a) (w : Pos n) :
    Positive ρ T (x:=x*w) (y:=y*w) (a ⊗ₖ 1) := by
  obtain ⟨u,A,hA,rfl⟩ := ha
  exact ⟨u,_,(Plain.assoc' _ _ _).trans ((hA.prod (Plain.id w)).trans (Plain.assoc _ _ _)),
    (Rep.close_pad A).symm⟩

variable (hs : Function.Involutive (antipode K (A:=J)))
include hs
theorem hom (ha : Positive ρ T a) : Rep.Hom (act ρ x) (act ρ y) a := by
  obtain ⟨u,A,hA,rfl⟩ := ha
  exact Rep.close_hom (act ρ u) _ _ hs hA.hom

theorem front (ha : Positive ρ T a) (w : Pos n) :
    Positive ρ T (x:=w*x) (y:=w*y) (1 ⊗ₖ a) := by
  have q := (pre (Plain.under hs w x) (ha.pad w)).post (Plain.over y w)
  rw [← Matrix.mul_assoc,Rep.natural T _ _ _ _ (ha.hom hs) (Rep.identity (act ρ w)),
    Matrix.mul_assoc,Rep.inverse_cross T _ _ hs,Matrix.mul_one] at q
  exact q

theorem trans (ha : Positive ρ T a) (hb : Positive ρ T b) :
    Positive ρ T (b*a) := by
  obtain ⟨u,B,hB,rfl⟩ := hb
  rw [Rep.close_pre]
  exact ((ha.front hs u).post hB).close

theorem prod {c : Mat d K z w} (ha : Positive ρ T a) (hc : Positive ρ T c) :
    Positive ρ T (x:=x*z) (y:=y*w) (a ⊗ₖ c) := by
  have h := (ha.pad z).trans hs (hc.front hs y)
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at h
  exact h

theorem trace [CharZero K] {a : Mat d K x x} (ha : Positive ρ T a)
    {Allowed : K → Prop} (h : Closures ρ T Allowed) :
    Allowed a.trace := by
  obtain ⟨u,A,hA,rfl⟩ := ha
  rw [Rep.close_total]
  exact hA.trace hs h

end Positive
end Pos
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Two cancellation identities for turning an oriented crossing -/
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
namespace BraidClosure

theorem inside_cancel :
    (∑ i, ∑ j, (T.l i * T.l j) ⊗ₜ[K] (T.r j * S (T.r i))) = 1 := by
  let F := (LinearMap.mul' K J).comp ((S).lTensor J)
  have h := congrArg (F.lTensor J) T.hex_r
  simp only [F,map_sum,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.mul'_apply,
    mul_antipode_lTensor_comul_apply] at h
  rw [← h]
  simp only [Algebra.algebraMap_eq_smul_one,← smul_tmul,← sum_tmul,T.counit_r,
    Algebra.TensorProduct.one_def]

theorem outside_cancel :
    (∑ i, ∑ j, (S (T.r j) * T.r i) ⊗ₜ[K] (T.l i * T.l j)) = 1 := by
  let F := (LinearMap.mul' K J).comp ((S).rTensor J)
  have h := congrArg (fun z => TensorProduct.comm K J J (F.lTensor J z)) T.hex_r
  simp only [F,map_sum,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
    LinearMap.comp_apply,LinearMap.mul'_apply,mul_antipode_rTensor_comul_apply,
    TensorProduct.comm_tmul] at h
  rw [← h]
  simp only [Algebra.algebraMap_eq_smul_one,smul_tmul,← tmul_sum,T.counit_r,
    Algebra.TensorProduct.one_def]

theorem peel :
    (∑ j, ∑ i, (T.l j * T.l i) ⊗ₜ[K]
      (comul (R:=K) (T.r i) * ((1:J) ⊗ₜ[K] S (T.r j)))) =
      ∑ i, T.l i ⊗ₜ[K] (T.r i ⊗ₜ[K] 1) := by
  have h (j : Fin T.n) := congrArg (TensorProduct.map (LinearMap.mulLeft K (T.l j))
    (LinearMap.mulRight K ((1:J) ⊗ₜ[K] S (T.r j)))) T.hex_r
  simp only [map_sum,TensorProduct.map_tmul,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one] at h
  simp only [h]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := congrArg (TensorProduct.map (LinearMap.mulRight K (T.l k))
    (TensorProduct.mk K J J (T.r k))) (inside_cancel T)
  simpa only [map_sum,Algebra.TensorProduct.one_def,TensorProduct.map_tmul,
    LinearMap.mulRight_apply,TensorProduct.mk_apply,one_mul,mul_assoc] using hc

variable (hs : Function.Involutive (antipode K (A:=J)))

theorem unwind :
    (∑ j, ∑ i,
      (S (T.r j) ⊗ₜ[K] (T.l i * T.l j * (T.reverse hs).twist)) * comul (R:=K) (T.r i)) = 1 := by
  let c := (T.reverse hs).twist
  have h (j : Fin T.n) := congrArg (fun z => LinearMap.mul' K (J ⊗[K] J)
    ((TensorProduct.map (TensorProduct.mk K J J (S (T.r j))) LinearMap.id)
      ((LinearMap.mulRight K (T.l j * c)).rTensor (J ⊗[K] J) z))) T.hex_r
  simp only [map_sum,LinearMap.rTensor_tmul,TensorProduct.map_tmul,TensorProduct.mk_apply,
    LinearMap.id_apply,LinearMap.mul'_apply,LinearMap.mulRight_apply,mul_assoc] at h
  simp only [mul_assoc,show (T.reverse hs).twist = c from rfl,h,Algebra.TensorProduct.tmul_mul_tmul]
  rw [Finset.sum_comm]
  have hc (i : Fin T.n) := congrArg (fun z => (1:J) ⊗ₜ[K] T.l i * z *
    ((1:J) ⊗ₜ[K] (c * T.r i))) (outside_cancel T)
  simp only [Finset.mul_sum,Finset.sum_mul,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul,mul_assoc] at hc
  calc
    _ = ∑ i, (1:J) ⊗ₜ[K] (T.l i * (c * T.r i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact hc i
    _ = (1:J) ⊗ₜ[K] (c * (T.reverse hs).curl) := by
      rw [T.curl_reverse hs,Finset.mul_sum,TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc,← ((T.reverse hs).twist_commute hs (T.l i)).eq,mul_assoc]
    _ = 1 := by rw [show c * (T.reverse hs).curl = 1 from (T.reverse hs).twist_curl hs]
                exact (Algebra.TensorProduct.one_def).symm

end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Turning a lower input through an intertwiner -/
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

def rail (K : Type*) [Field K] (J : Type*) [Ring J] [HopfAlgebra K J] :
    J →ₐ[K] J ⊗[K] J := Algebra.TensorProduct.includeRight

theorem rail_eq (x : J) : rail K J x = (1:J) ⊗ₜ[K] x := rfl

variable (b : Matrix (X × Y) (Z × W) K)
variable (hs : Function.Involutive (antipode K (A:=J)))

def spool (c : J ⊗[K] J) : J ⊗[K] (J ⊗[K] J) →ₗ[K] Matrix (X × Y) (Z × W) K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun x y => external P Q (rail K J x * c) * b * external R U y)
    (by intros; simp only [map_add,add_mul,Matrix.add_mul])
    (by intros; simp only [map_smul,smul_mul_assoc,Matrix.smul_mul])
    (by intros; simp only [map_add,Matrix.mul_add])
    (by intros; simp only [map_smul,Matrix.mul_smul]))

theorem spool_apply (c : J ⊗[K] J) (x : J) (y : J ⊗[K] J) :
    spool P Q R U b c (x ⊗ₜ[K] y) = external P Q (rail K J x * c) * b * external R U y := rfl

def returnLeg (j : Fin T.n) : J ⊗[K] J := S (T.r j) ⊗ₜ[K] (T.l j * (T.reverse hs).twist)

theorem feeding (hb : Hom (pair R U) (pair P Q) b) :
    (∑ j, ∑ i,
      external P Q (rail K J (T.l i) * returnLeg T hs j) * b *
        external R U (T.r i ⊗ₜ[K] 1)) =
    ∑ k, external P Q (rail K J (T.l k)) * b * external R U (rail K J (S (T.r k))) := by
  have h (j : Fin T.n) := congrArg (spool P Q R U b (returnLeg T hs j)) (BraidClosure.peel T)
  simp only [map_sum,spool_apply] at h
  simp_rw [← h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : ∑ j, ∑ i, external P Q
      (rail K J (T.l i) * returnLeg T hs j * comul (R:=K) (T.r i)) = 1 := by
    have hu := congrArg (external P Q) (BraidClosure.unwind T hs)
    simpa only [rail_eq,returnLeg,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
      mul_assoc,map_one,map_sum] using hu
  nth_rw 1 [← Matrix.mul_one (external P Q (rail K J (T.l k))),← he]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hb' : b * external R U (comul (T.r i)) = external P Q (comul (T.r i)) * b := (hb _).symm
  simp only [map_mul,← rail_eq,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc b,hb',Matrix.mul_assoc]

def feedL : J ⊗[K] J →ₗ[K] Matrix (X × Y) (Z × W) K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun x y => ((1 : Matrix X X K) ⊗ₖ Q x) * b * ((1 : Matrix Z Z K) ⊗ₖ U y))
    (by intros; simp only [map_add,Matrix.kronecker_add,Matrix.add_mul])
    (by intros; simp only [map_smul,Matrix.kronecker_smul,Matrix.smul_mul])
    (by intros; simp only [map_add,Matrix.kronecker_add,Matrix.mul_add])
    (by intros; simp only [map_smul,Matrix.kronecker_smul,Matrix.mul_smul]))

theorem feedL_apply (x y : J) :
    feedL Q U b (x ⊗ₜ[K] y) = ((1 : Matrix X X K) ⊗ₖ Q x) * b * ((1 : Matrix Z Z K) ⊗ₖ U y) := rfl

def feed := feedL Q U b T.invRaw

theorem feed_eq (hb : Hom (pair R U) (pair P Q) b) :
    feed T Q U b = ∑ j, ∑ i,
      (P (S (T.r j)) ⊗ₖ Q (T.l i * T.l j * (T.reverse hs).twist)) * b *
        (R (T.r i) ⊗ₖ (1 : Matrix W W K)) := by
  have h := feeding T P Q R U b hs hb
  rw [feed,← T.inv_right hs,map_sum]
  simpa only [feedL_apply,rail_eq,returnLeg,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_assoc,external_apply,map_one] using h.symm

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Opening a return strand by a crossed feedback connection -/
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

def turn (e : Matrix (Y × X) (Z × W) K) (c : Matrix (Z × Y) (Y × Z) K) :
    Matrix (X × Y) (Z × W) K :=
  Matrix.of fun a b => ∑ k, ∑ u, e (k,a.1) (u,b.2) * c (u,a.2) (k,b.1)

theorem turn_cross (e : Matrix (Y × X) (Z × W) K) :
    turn e (crossing Q R T) = ∑ i,
      ((1 : Matrix X X K) ⊗ₖ Q (T.l i)) * (shift K (Equiv.prodComm Y X) * e) *
        (R (T.r i) ⊗ₖ (1 : Matrix W W K)) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp only [turn,Matrix.of_apply,cross_entry,Finset.mul_sum,Matrix.sum_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_apply,Fintype.sum_prod_type,shift,Matrix.one_apply,
    ite_mul,mul_ite,Finset.sum_mul,ite_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
  ring

def toss (b : Matrix (X × Y) (Z × W) K) :
    Matrix (Y × X) (Z × W) K :=
  crossing P Q (T.reverse hs) * ((1 : Matrix X X K) ⊗ₖ Q (T.reverse hs).twist) * b

theorem toss_eq (b : Matrix (X × Y) (Z × W) K) :
    shift K (Equiv.prodComm Y X) * toss T P Q hs b =
    ∑ j, (P (S (T.r j)) ⊗ₖ Q (T.l j * (T.reverse hs).twist)) * b := by
  have h : shift K (Equiv.prodComm Y X) * crossing P Q (T.reverse hs) =
      external P Q (T.reverse hs).raw := by
    rw [crossing,← Matrix.mul_assoc,show shift K (Equiv.prodComm Y X) *
      shift K (Equiv.prodComm X Y) = 1 from shift_shift (Equiv.prodComm X Y),Matrix.one_mul]
  rw [toss,← Matrix.mul_assoc,← Matrix.mul_assoc,h]
  simp only [Crossing.raw,map_sum,external_apply,Matrix.sum_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,← map_mul]
  rfl

theorem feed_turn (b : Matrix (X × Y) (Z × W) K) (hb : Hom (pair R U) (pair P Q) b) :
    turn (toss T P Q hs b) (crossing Q R T) = feed T Q U b := by
  rw [turn_cross,toss_eq,feed_eq T P Q R U b hs hb,Finset.sum_comm]
  simp only [Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,← map_mul,mul_assoc]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Joining two positive operators, with one strand directed back -/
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
variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def splice (b : Matrix (X × Y) (Z × W) K) (a : Matrix (W × O) (Y × I) K) :
    Matrix (X × O) (Z × I) K :=
  Matrix.of fun p q => ∑ y, ∑ w, b (p.1,y) (q.1,w) * a (w,p.2) (y,q.2)

def shoulder (e : Matrix (Y × X) (Z × W) K) (O : Type) [Fintype O] [DecidableEq O] :
    Matrix (Y × X × O) (Z × W × O) K :=
  shift K (Equiv.prodAssoc Y X O) * (e ⊗ₖ 1) * shift K (Equiv.prodAssoc Z W O).symm

theorem shoulder_eq (e : Matrix (Y × X) (Z × W) K) (x : X) (y : Y) (z : Z) (w : W) (i j : O) :
    shoulder e O (y,x,i) (z,w,j) = e (y,x) (z,w) * (1 : Matrix O O K) i j := by
  rw [shoulder,mul_shift,shift_mul]
  rfl

theorem shoulder_pre (c : Matrix (Z × Y) (Y × Z) K) (a : Matrix (W × O) (Y × I) K)
    (z : Z) (w : W) (u : Z) (k : Y) (i : I) (o : O) :
    (((1 : Matrix Z Z K) ⊗ₖ a) * shoulder c I) (u,w,o) (k,z,i) =
      ∑ y, a (w,o) (y,i) * c (u,y) (k,z) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,shoulder_eq,Matrix.one_apply,ite_mul,mul_ite]

theorem splice_eq (e : Matrix (Y × X) (Z × W) K) (c : Matrix (Z × Y) (Y × Z) K)
    (a : Matrix (W × O) (Y × I) K) :
    splice (turn e c) a =
      closeL (shoulder e O * (((1 : Matrix Z Z K) ⊗ₖ a) * shoulder c I)) := by
  ext ⟨x,o⟩ ⟨z,i⟩
  simp only [splice,turn,closeL,Matrix.of_apply,Finset.sum_mul]
  have ht (k : Y) : (shoulder e O * (((1 : Matrix Z Z K) ⊗ₖ a) * shoulder c I)) (k,x,o) (k,z,i) =
      ∑ u, ∑ w, ∑ y, e (k,x) (u,w) * (a (w,o) (y,i) * c (u,y) (k,z)) := by
    rw [Matrix.mul_apply]
    simp [Fintype.sum_prod_type,shoulder_eq,shoulder_pre,Matrix.one_apply,
      ite_mul,mul_ite,Finset.mul_sum]
  simp_rw [ht]
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end
