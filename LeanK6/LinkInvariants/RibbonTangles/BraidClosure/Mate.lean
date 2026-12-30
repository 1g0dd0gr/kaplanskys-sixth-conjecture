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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Positive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Signed operators and their all-positive mates -/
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


def rotate (f : Matrix (Z × X) (I × O) K) : Matrix (X × O) (Z × I) K :=
  Matrix.of fun p q => f (q.1,p.1) (q.2,p.2)

def rewind (f : Matrix (X × O) (Z × I) K) : Matrix (Z × X) (I × O) K :=
  Matrix.of fun p q => f (p.2,q.2) (p.1,q.1)

theorem rotate_rewind (f : Matrix (X × O) (Z × I) K) : rotate (rewind f) = f := rfl
theorem rewind_rotate (f : Matrix (Z × X) (I × O) K) : rewind (rotate f) = f := rfl

def mate (hs : Function.Involutive S) (f : Matrix (X × Z) (I × O) K) :
    Matrix (X × O) (Z × I) K :=
  rotate (crossing P (dual R) (T.reverse hs) * f)

variable (hs : Function.Involutive (antipode K (A:=J)))

theorem unmate (f : Matrix (X × Z) (I × O) K) :
    crossing (dual R) P T * rewind (mate T P R hs f) = f := by
  rw [mate,rewind_rotate,← Matrix.mul_assoc,inverse_cross T _ _ hs,Matrix.one_mul]

def loopBack (b : Matrix (X × Y) (Z × W) K) : Matrix (Z × X) (Y × W) K :=
  Matrix.of fun p q => b (p.2,q.1) (p.1,q.2)

theorem lanes (b : Matrix (X × Y) (Z × W) K) (A : Matrix Y Y K) (B : Matrix W W K)
    (x : X) (y : Y) (z : Z) (w : W) :
    (((1 : Matrix X X K) ⊗ₖ A) * b * ((1 : Matrix Z Z K) ⊗ₖ B)) (x,y) (z,w) =
      ∑ w', ∑ y', A y y' * b (x,y') (z,w') * B w' w := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have h (u : Z) (v : W) : (((1 : Matrix X X K) ⊗ₖ A) * b) (x,y) (u,v) =
      ∑ y', A y y' * b (x,y') (u,v) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  simp [h,Matrix.one_apply,mul_ite,← Finset.sum_mul]

theorem feed_rewind (b : Matrix (X × Y) (Z × W) K) :
    loopBack (feed T Q U b) = rewind b * crossing (dual Q) U T := by
  ext ⟨z,x⟩ ⟨y,w⟩
  rw [feed,Crossing.invRaw,map_sum]
  simp only [loopBack,rewind,Matrix.of_apply,Matrix.sum_apply,feedL_apply,lanes]
  conv_rhs => rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.of_apply,cross_entry,dual_apply,Matrix.transpose_apply,Finset.mul_sum]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s:=Finset.univ (α:=W))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun y' _ => by ring

theorem rotate_mul (b : Matrix (X × Y) (Z × W) K) (a : Matrix (W × O) (Y × I) K) :
    rotate (loopBack b * rewind a) = splice b a := by
  ext ⟨x,o⟩ ⟨z,i⟩
  simp [rotate,loopBack,rewind,Matrix.mul_apply,Fintype.sum_prod_type,splice]

theorem mate_mul (g : Matrix (X × Z) (W × Y) K) (f : Matrix (W × Y) (I × O) K) :
    mate T P R hs (g * f) = splice (feed T Q U (mate T P R hs g)) (mate T U Q hs f) := by
  rw [← rotate_mul,feed_rewind,Matrix.mul_assoc,unmate]
  rw [mate,mate,rewind_rotate,Matrix.mul_assoc]

theorem mate_one :
    mate T P Q hs (1 : Matrix (X × Y) (X × Y) K) = crossing Q P T := by
  ext ⟨x,y⟩ ⟨a,b⟩
  rw [mate,Matrix.mul_one,rotate,Matrix.of_apply,cross_entry,cross_entry]
  have h := congrArg (fun z => external Q P z (y,x) (a,b)) T.simultaneous
  simp only [Crossing.raw,map_sum,Matrix.sum_apply,external_apply,Matrix.kronecker_apply] at h
  simpa only [Crossing.reverse,dual_apply,Matrix.transpose_apply,mul_comm] using h

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # The trace of a signed word closes with exactly one reverse crossing -/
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

theorem crossed_dual (x y : X) (u v : Y) :
    crossing (dual Q) P T (x,u) (v,y) = crossing P Q (T.reverse hs) (v,x) (y,u) := by
  have h := congrArg (fun z => external Q P z (v,x) (u,y)) (T.inv_right hs)
  simp only [Crossing.invRaw,map_sum,Matrix.sum_apply,external_apply,Matrix.kronecker_apply] at h
  simpa only [cross_entry,Crossing.reverse,dual_apply,Matrix.transpose_apply,mul_comm] using h.symm

theorem trace_turn (a : Matrix (X × Y) (Y × X) K) :
    (crossing (dual Q) P T * rewind a).trace = (crossing P Q (T.reverse hs) * a).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,rewind,
    Matrix.of_apply,crossed_dual T P Q hs]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem trace_mate (f : Matrix (X × Y) (X × Y) K) :
    f.trace = (crossing P Q (T.reverse hs) * mate T P Q hs f).trace :=
  (congrArg Matrix.trace (unmate T P Q hs f)).symm.trans (trace_turn T P Q hs _)

theorem curl_close :
    closeL (crossing P P T) = P (T.reverse hs).curl := by
  ext i j
  simp only [closeL,Matrix.of_apply,cross_entry,T.curl_reverse hs,map_sum,
    Matrix.sum_apply,map_mul,Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem curl_close' :
    closeL (crossing P P (T.reverse hs)) = P T.curl := by
  ext i j
  simp only [closeL,Matrix.of_apply,cross_entry,T.curl_alt hs,Crossing.reverse,map_sum,
    Matrix.sum_apply,map_mul,Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Signed sectors: identities, composition, and the full trace -/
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

namespace Positive
variable (hs : Function.Involutive (antipode K (A:=J)))

include hs in
theorem curl (x : Pos n) : Positive ρ T (x:=x) (y:=x) (act ρ x T.curl) := by
  rw [← Rep.curl_close' T (act ρ x) hs]
  exact (Plain.under (ρ:=ρ) (T:=T) hs x x).pos.close

theorem twist [CharZero K] [∀ i, NeZero (d i)] (x : Pos n) :
    Positive ρ T (x:=x) (y:=x) (act ρ x (T.reverse hs).twist) := by
  rw [← T.S_curl_reverse hs,T.antipode_curl ρ hs]
  exact curl T ρ hs x

variable {ρ T} {x y z w i o : Pos n}

theorem shoulder {e : Mat d K (z*w) (y*x)} (he : Positive ρ T e) (o : Pos n) :
    Positive ρ T (x:=z*(w*o)) (y:=y*(x*o)) (Rep.shoulder e (V d o)) :=
  pre (Plain.assoc' _ _ _) ((he.pad o).post (Plain.assoc _ _ _))

include hs in
theorem splice [CharZero K] [∀ j, NeZero (d j)] {b : Mat d K (z*w) (x*y)}
    {a : Mat d K (y*i) (w*o)} (hb : Positive ρ T b) (ha : Positive ρ T a) :
    Positive ρ T (x:=z*i) (y:=x*o) (Rep.splice (Rep.feed T (act ρ y) (act ρ w) b) a) := by
  rw [← Rep.feed_turn T (act ρ x) (act ρ y) (act ρ z) (act ρ w) hs b (hb.hom hs),
    Rep.splice_eq]
  have ht : Positive ρ T (x:=z*w) (y:=y*x) (Rep.toss T (act ρ x) (act ρ y) hs b) :=
    hb.trans hs (((twist T ρ hs y).front hs x).post (Plain.under hs x y))
  exact (((Plain.over (ρ:=ρ) (T:=T) y z).pos.shoulder i).trans hs
    (ha.front hs z)).trans hs (ht.shoulder o) |>.close

end Positive
end Pos

structure Sector (n : ℕ) where
  pos : Pos n
  neg : Pos n

open Pos
namespace Sector
variable (hs : Function.Involutive (antipode K (A:=J)))

instance : One (Sector n) := ⟨⟨1,1⟩⟩
instance : Mul (Sector n) := ⟨fun x y => ⟨x.pos * y.pos,y.neg * x.neg⟩⟩

abbrev VX (d : Fin n → ℕ) (x : Sector n) := V d x.pos × V d x.neg
abbrev Lin (d : Fin n → ℕ) (K : Type*) (x y : Sector n) := Matrix (VX d y) (VX d x) K
abbrev action (x : Sector n) := Rep.pair (act ρ x.pos) (Rep.dual (act ρ x.neg))

def Signed (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J) (hs : Function.Involutive S)
    {x y : Sector n} (a : Lin d K x y) : Prop :=
  Positive ρ T (x:=y.neg*x.pos) (y:=y.pos*x.neg)
    (Rep.mate T (act ρ y.pos) (act ρ y.neg) hs a)

namespace Signed
theorem id (x : Sector n) : Signed ρ T hs (x:=x) (y:=x) 1 := by
  rw [Signed,Rep.mate_one]
  exact (Plain.over x.neg x.pos).pos

variable {ρ T hs} {x y z : Sector n} {a : Lin d K x y} {b : Lin d K y z}

theorem trans [CharZero K] [∀ i, NeZero (d i)] (ha : Signed ρ T hs a) (hb : Signed ρ T hs b) :
    Signed ρ T hs (b*a) := by
  unfold Signed at *
  rw [Rep.mate_mul T _ (act ρ y.neg) _ (act ρ y.pos)]
  exact hb.splice hs ha

theorem trace [CharZero K] {a : Lin d K x x} (ha : Signed ρ T hs a)
    {Allowed : K → Prop} (h : Closures ρ T Allowed) :
    Allowed a.trace := by
  unfold Signed at ha
  rw [Rep.trace_mate T (act ρ x.pos) (act ρ x.neg) hs]
  exact (ha.post (Plain.under hs x.pos x.neg)).trace hs h

end Signed
end Sector
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Sorting the two signs of a tensor product into separate blocks -/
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


def pack (X W : Type) [DecidableEq X] [DecidableEq W] (c : Matrix (Z × Y) (Y × Z) K) :
    Matrix ((X × Z) × (W × Y)) ((X × Y) × (Z × W)) K :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then
    if p.2.1 = q.2.2 then c (p.1.2,p.2.2) (q.1.2,q.2.1) else 0 else 0

def unpack (X W : Type) [DecidableEq X] [DecidableEq W] (d : Matrix (Y × Z) (Z × Y) K) :
    Matrix ((X × Y) × (Z × W)) ((X × Z) × (W × Y)) K :=
  (pack X W dᵀ)ᵀ

variable (c : Matrix (Z × Y) (Y × Z) K) (d : Matrix (Y × Z) (Z × Y) K)

theorem mul_pack (a : Matrix I ((X × Z) × (W × Y)) K) (i : I)
    (x : X) (y : Y) (z : Z) (w : W) :
    (a * pack X W c) i ((x,y),z,w) = ∑ v, ∑ u, a i ((x,v),w,u) * c (v,u) (y,z) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,pack,mul_ite]

theorem pack_mul (a : Matrix ((X × Y) × (Z × W)) I K) (i : I)
    (x : X) (y : Y) (z : Z) (w : W) :
    (pack X W c * a) ((x,z),w,y) i = ∑ u, ∑ v, c (z,y) (u,v) * a ((x,u),v,w) i := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,pack,ite_mul]

theorem mul_unpack (a : Matrix I ((X × Y) × (Z × W)) K) (i : I)
    (x : X) (y : Y) (z : Z) (w : W) :
    (a * unpack X W d) i ((x,z),w,y) = ∑ u, ∑ v, a i ((x,u),v,w) * d (u,v) (z,y) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,unpack,pack,mul_ite]

theorem unpack_mul (a : Matrix ((X × Z) × (W × Y)) I K) (i : I)
    (x : X) (y : Y) (z : Z) (w : W) :
    (unpack X W d * a) ((x,y),z,w) i = ∑ v, ∑ u, d (y,z) (v,u) * a ((x,v),w,u) i := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,unpack,pack,ite_mul]

theorem pack_unpack (X W : Type) [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]
    (h : c * d = 1) : pack X W c * unpack X W d = 1 := by
  ext ⟨⟨x,z⟩,w,y⟩ ⟨⟨a,t⟩,b,s⟩
  rw [mul_unpack]
  by_cases hx : x=a <;> by_cases hw : w=b
  · subst a; subst b
    have hh := congrArg (fun A => A (z,y) (t,s)) h
    simpa [pack,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] using hh
  all_goals simp [pack,hx,hw,Matrix.one_apply]

theorem unpack_pack (X W : Type) [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]
    (h : d * c = 1) : unpack X W d * pack X W c = 1 := by
  ext ⟨⟨x,y⟩,z,w⟩ ⟨⟨a,s⟩,t,b⟩
  rw [mul_pack]
  by_cases hx : a=x <;> by_cases hw : b=w
  · subst a; subst b
    have hh := congrArg (fun A => A (y,z) (s,t)) h
    simpa [unpack,pack,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] using hh
  all_goals simp [unpack,pack,hx,hw,Matrix.one_apply,eq_comm (a:=x) (b:=a),eq_comm (a:=w) (b:=b)]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Entry forms of the two hexagons, and rotated crossings -/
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

theorem cross_pair_left (x a : X) (y b : Y) (z c : Z) :
    crossing (pair P Q) R T (z,x,y) ((a,b),c) =
      ∑ u, crossing P R T (z,x) (a,u) * crossing Q R T (u,y) (b,c) := by
  let F := (Matrix.entryLinearMap K K (x,y) (a,b)).comp (external P Q).toLinearMap
  let G := LinearMap.mul' K K ∘ₗ TensorProduct.map F (coeff R z c)
  have h := congrArg G T.hex_l
  simp only [map_sum,G,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    F,AlgHom.toLinearMap_apply,Matrix.entryLinearMap_apply,external_apply,coeff_apply,
    Matrix.kronecker_apply,← pair_eq] at h
  rw [cross_entry]
  conv_lhs => arg 2; ext i; rw [mul_comm]
  rw [h]
  simp only [map_mul,Matrix.mul_apply,Finset.mul_sum,cross_entry,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem cross_pair_right (x a : X) (y b : Y) (z c : Z) :
    crossing P (pair Q R) T ((y,z),x) (a,b,c) =
      ∑ u, crossing P R T (z,x) (u,c) * crossing P Q T (y,u) (a,b) := by
  let F := (Matrix.entryLinearMap K K (y,z) (b,c)).comp (external Q R).toLinearMap
  let G := LinearMap.mul' K K ∘ₗ TensorProduct.map (coeff P x a) F
  have h := congrArg G T.hex_r
  simp only [map_sum,G,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    F,AlgHom.toLinearMap_apply,Matrix.entryLinearMap_apply,external_apply,coeff_apply,
    Matrix.kronecker_apply,← pair_eq] at h
  rw [cross_entry]
  conv_lhs => arg 2; ext i; rw [mul_comm]
  rw [h]
  simp only [map_mul,Matrix.mul_apply,Finset.mul_sum,cross_entry,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

def flipOut (hs : Function.Involutive S) := crossing P (dual Q) (T.reverse hs)

variable (hs : Function.Involutive (antipode K (A:=J)))

theorem flipOut_eq (x a : X) (y b : Y) :
    flipOut T P Q hs (y,x) (a,b) = crossing Q P T (x,b) (y,a) := by
  have h := congrArg (fun M => M (x,b) (y,a)) (mate_one T P Q hs)
  simpa only [flipOut,mate,rotate,Matrix.mul_one,Matrix.of_apply] using h

theorem flip_factor (x a : X) (y b : Y) (z c : Z) (w d : W) :
    flipOut T (pair P R) (pair U Q) hs ((w,y),x,z) ((a,c),d,b) =
    ∑ u, ∑ v, ∑ r, ∑ s,
      flipOut T P U hs (w,x) (r,s) * flipOut T P Q hs (y,r) (a,u) *
      flipOut T R U hs (s,z) (v,d) * flipOut T R Q hs (u,v) (c,b) := by
  rw [flipOut_eq,cross_pair_left]
  simp only [Fintype.sum_prod_type,cross_pair_right,Finset.mul_sum,Finset.sum_mul,flipOut_eq]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end
