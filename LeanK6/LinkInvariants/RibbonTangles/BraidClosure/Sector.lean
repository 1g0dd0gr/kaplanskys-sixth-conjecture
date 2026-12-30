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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Mate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # The top of a tensor of two signed operators: one corner cancels. -/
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

variable (hs : Function.Involutive (antipode K (A:=J)))

def net (Y Z : Type) [DecidableEq Y] [DecidableEq Z] (D : Matrix (W × X) (X × W) K) :
    Matrix ((W × Y) × (X × Z)) ((Y × X) × (W × Z)) K :=
  Matrix.of fun p q => if p.1.2 = q.1.1 then
    if p.2.2 = q.2.2 then D (p.1.1,p.2.1) (q.1.2,q.2.1) else 0 else 0

theorem net_mul (D : Matrix (W × X) (X × W) K) (f : Matrix (Y × X) I K)
    (g : Matrix (W × Z) O K) (w : W) (y : Y) (x : X) (z : Z) (i : I) (o : O) :
    (net Y Z D * (f ⊗ₖ g)) ((w,y),x,z) (i,o) =
    ∑ r, ∑ s, D (w,x) (r,s) * f (y,r) i * g (s,z) o := by
  simp [net,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_assoc]

theorem net_factor :
    flipOut T (pair P R) (pair U Q) hs = net Y Z (flipOut T P U hs) *
      (flipOut T P Q hs ⊗ₖ flipOut T R U hs) * unpack X W (flipOut T R Q hs) := by
  ext ⟨⟨w,y⟩,x,z⟩ ⟨⟨a,c⟩,d,b⟩
  rw [flip_factor,mul_unpack]
  simp only [net_mul,Finset.sum_mul]

theorem net_pack :
    flipOut T (pair P R) (pair U Q) hs * pack X W (crossing (dual Q) R T) =
      net Y Z (flipOut T P U hs) * (flipOut T P Q hs ⊗ₖ flipOut T R U hs) := by
  rw [net_factor,Matrix.mul_assoc,unpack_pack (crossing (dual Q) R T) (flipOut T R Q hs) X W (cross_inverse T (dual Q) R hs),
    Matrix.mul_one]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Positive action in the two middle places of a fourfold tensor -/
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


def mid (I O : Type) [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (a : Matrix (X × Y) (Z × W) K) :
    Matrix ((I × X) × (Y × O)) ((I × Z) × (W × O)) K :=
  shift K (Equiv.prodAssoc I X (Y × O)).symm *
    ((1 : Matrix I I K) ⊗ₖ shoulder a O) * shift K (Equiv.prodAssoc I Z (W × O))

theorem mid_entry (a : Matrix (X × Y) (Z × W) K) (x : X) (y : Y) (z : Z) (w : W)
    (i j : I) (p q : O) :
    mid I O a ((i,x),y,p) ((j,z),w,q) =
      (if i=j then if p=q then a (x,y) (z,w) else 0 else 0) := by
  rw [mid,mul_shift,shift_mul]
  simp [shoulder_eq,Matrix.one_apply,ite_mul,mul_ite]
  split_ifs <;> rfl

variable {L : Type}
theorem mid_mul (a : Matrix (X × Y) (Z × W) K)
    (b : Matrix ((I × Z) × (W × O)) L K) (i : I) (o : O) (x : X) (y : Y) (l : L) :
    (mid I O a * b) ((i,x),y,o) l =
    ∑ z, ∑ w, a (x,y) (z,w) * b ((i,z),w,o) l := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,mid_entry,ite_mul]

theorem mul_mid (b : Matrix L ((I × X) × (Y × O)) K)
    (a : Matrix (X × Y) (Z × W) K) (l : L) (i : I) (o : O) (z : Z) (w : W) :
    (b * mid I O a) l ((i,z),w,o) =
    ∑ x, ∑ y, b l ((i,x),y,o) * a (x,y) (z,w) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,mid_entry,mul_ite]

end Rep
namespace BraidClosure.Pos.Positive
variable (hs : Function.Involutive (antipode K (A:=J)))
variable {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d} {T : Crossing K J}
variable {x y z w : Pos n}
include hs in
theorem mid {a : Mat d K (z*w) (x*y)} (ha : Positive ρ T a) (i o : Pos n) :
    Positive ρ T (x:=(i*z)*(w*o)) (y:=(i*x)*(y*o)) (Rep.mid (V d i) (V d o) a) :=
  pre (Plain.assoc i z (w*o)) (((ha.shoulder o).front hs i).post (Plain.assoc' i x (y*o)))

end BraidClosure.Pos.Positive
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Sorting the signed product is an ordinary tensor-and-crossing word on mates -/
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
variable {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
variable (E : J →ₐ[K] Matrix O O K) (F : J →ₐ[K] Matrix L L K)
variable (hs : Function.Involutive (antipode K (A:=J)))


theorem rotate_net (a : Matrix (Y × X) (I × O) K) (b : Matrix (W × Z) (L × M) K) :
    rotate (net Y Z (flipOut T P U hs) * (a ⊗ₖ b) * unpack I M (flipOut T F E hs)) =
      mid X O (rotate b) * (crossing U P T ⊗ₖ crossing E F T) * mid W L (rotate a) := by
  ext ⟨⟨x,z⟩,m,o⟩ ⟨⟨w,y⟩,i,l⟩
  change (net Y Z (flipOut T P U hs) * (a ⊗ₖ b) * unpack I M (flipOut T F E hs)) ((w,y),x,z) ((i,l),m,o) = _
  rw [mul_unpack,mul_mid]
  simp only [net_mul,mid_mul,Matrix.kronecker_apply,flipOut_eq,
    rotate,Matrix.of_apply,Finset.sum_mul]
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mate_tensor (f : Matrix (X × Y) (I × O) K) (g : Matrix (Z × W) (L × M) K) :
    mate T (pair P R) (pair U Q) hs
      (pack X W (crossing (dual Q) R T) * (f ⊗ₖ g) * unpack I M (flipOut T F E hs)) =
    mid X O (mate T R U hs g) * (crossing U P T ⊗ₖ crossing E F T) *
      mid W L (mate T P Q hs f) := by
  change rotate (flipOut T (pair P R) (pair U Q) hs *
      (pack X W (crossing (dual Q) R T) * (f ⊗ₖ g) * unpack I M (flipOut T F E hs))) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,net_pack,Matrix.mul_assoc (net Y Z _),
    ← Matrix.mul_kronecker_mul,rotate_net]
  rfl

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # The tensor of signed sectors, normalized by crossing the middle pair -/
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
theorem mate_sides (hs : Function.Involutive S) (f : Matrix X Z K) (g : Matrix W Y K) :
    mate T P Q hs (f ⊗ₖ gᵀ) = ((1 : Matrix X X K) ⊗ₖ g) * crossing Q P T *
      ((1 : Matrix Y Y K) ⊗ₖ f) := by
  ext ⟨x,w⟩ ⟨y,z⟩
  change (flipOut T P Q hs * (f ⊗ₖ gᵀ)) (y,x) (z,w) = _
  have h (a : X) (b : Y) :
      (((1 : Matrix X X K) ⊗ₖ g) * crossing Q P T) (x,w) (b,a) =
      ∑ u, g w u * crossing Q P T (x,u) (b,a) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [h,Matrix.one_apply,flipOut_eq,mul_ite,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end Rep

namespace BraidClosure
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
open Pos
namespace Sector
variable (hs : Function.Involutive (antipode K (A:=J)))

def pack (x y : Sector n) : Matrix (VX d (x*y)) (VX d x × VX d y) K :=
  Rep.pack (V d x.pos) (V d y.neg) (Rep.crossing (Rep.dual (act ρ x.neg)) (act ρ y.pos) T)

def unpack (x y : Sector n) : Matrix (VX d x × VX d y) (VX d (x*y)) K :=
  Rep.unpack (V d x.pos) (V d y.neg) (Rep.flipOut T (act ρ y.pos) (act ρ x.neg) hs)

theorem pack_unpack (x y : Sector n) : pack T ρ x y * unpack T ρ hs x y = 1 :=
  Rep.pack_unpack _ _ _ _ (Rep.inverse_cross T (act ρ y.pos) (Rep.dual (act ρ x.neg)) hs)

theorem unpack_pack (x y : Sector n) : unpack T ρ hs x y * pack T ρ x y = 1 :=
  Rep.unpack_pack _ _ _ _ (Rep.cross_inverse T (Rep.dual (act ρ x.neg)) (act ρ y.pos) hs)

namespace Signed
variable {ρ T hs} {x y z w : Sector n}
theorem sides (hs : Function.Involutive S)
    {f : Mat d K x.pos y.pos} {g : Mat d K y.neg x.neg}
    (hf : Positive ρ T f) (hg : Positive ρ T g) :
    Signed ρ T hs (x:=x) (y:=y) (f ⊗ₖ gᵀ) := by
  rw [Signed,Rep.mate_sides]
  exact (hf.front hs y.neg).trans hs (Positive.pre (Plain.over y.neg y.pos) (hg.front hs y.pos))

theorem prod {a : Lin d K x y} {b : Lin d K z w}
    (ha : Signed ρ T hs a) (hb : Signed ρ T hs b) :
    Signed ρ T hs (x:=x*z) (y:=y*w) (pack T ρ y w * (a ⊗ₖ b) * unpack T ρ hs x z) := by
  unfold Signed at ha hb
  change Positive ρ T (x:=(w.neg*y.neg)*(x.pos*z.pos)) (y:=(y.pos*w.pos)*(z.neg*x.neg))
    (Rep.mate T (Rep.pair (act ρ y.pos) (act ρ w.pos)) (Rep.pair (act ρ w.neg) (act ρ y.neg))
      hs (Rep.pack (V d y.pos) (V d w.neg)
        (Rep.crossing (Rep.dual (act ρ y.neg)) (act ρ w.pos) T) *
        (a ⊗ₖ b) * Rep.unpack (V d x.pos) (V d z.neg) (Rep.flipOut T (act ρ z.pos) (act ρ x.neg) hs)))
  rw [Rep.mate_tensor]
  exact (ha.mid hs w.neg z.pos).trans hs
    (Positive.pre ((Plain.over w.neg y.pos).prod (Plain.over x.neg z.pos))
      (hb.mid hs y.pos x.neg))

end Signed
end Sector
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Additive closure of the signed calculus -/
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
open Pos
namespace Sector
variable (hs : Function.Involutive (antipode K (A:=J)))

inductive Good (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive S) {x y : Sector n} : Lin d K x y → Prop where
  | zero : Good ρ T hs 0
  | one {f : Lin d K x y} : Signed ρ T hs f → Good ρ T hs f
  | add {f g : Lin d K x y} : Good ρ T hs f → Good ρ T hs g → Good ρ T hs (f + g)

namespace Good
variable {ρ T hs} {x y z w : Sector n} {a : Lin d K x y} {b : Lin d K y z}

theorem id (x : Sector n) : Good ρ T hs (x:=x) (y:=x) 1 :=
  .one (Signed.id T ρ hs x)

theorem sum {ι : Type*} [Fintype ι] (f : ι → Lin d K x y)
    (h : ∀ i, Good ρ T hs (f i)) : Good ρ T hs (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (h i) ih

theorem trans [CharZero K] [∀ i, NeZero (d i)] (ha : Good ρ T hs a) (hb : Good ρ T hs b) :
    Good ρ T hs (b*a) := by
  induction ha with
  | zero => rw [Matrix.mul_zero]; exact .zero
  | add _ _ p q => rw [Matrix.mul_add]; exact .add p q
  | one f =>
    induction hb with
    | zero => rw [Matrix.zero_mul]; exact .zero
    | add _ _ p q => rw [Matrix.add_mul]; exact .add p q
    | one g => exact .one (f.trans g)

theorem prod {c : Lin d K z w} (ha : Good ρ T hs a) (hc : Good ρ T hs c) :
    Good ρ T hs (x:=x*z) (y:=y*w) (pack T ρ y w * (a ⊗ₖ c) * unpack T ρ hs x z) := by
  induction ha with
  | zero => simp only [Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul]; exact .zero
  | add _ _ p q => rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]; exact .add p q
  | one f =>
    induction hc with
    | zero => simp only [Matrix.kronecker_zero,Matrix.mul_zero,Matrix.zero_mul]; exact .zero
    | add _ _ p q => rw [Matrix.kronecker_add,Matrix.mul_add,Matrix.add_mul]; exact .add p q
    | one g => exact .one (f.prod g)

theorem trace [CharZero K] {a : Lin d K x x} (ha : Good ρ T hs a)
    {Allowed : K → Prop} (h : Closures ρ T Allowed) :
    Allowed a.trace := by
  induction ha with
  | zero => rw [Matrix.trace_zero]; exact h.zero
  | one f => exact f.trace h
  | add _ _ p q => rw [Matrix.trace_add]; exact h.add p q

end Good
end Sector
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
