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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Grid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Bracket changes of finite sector splittings -/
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


def regroup (d : Fin n → ℕ) (a b c : Sector n) : VX d ((a*b)*c) ≃ VX d (a*(b*c)) :=
  (Equiv.prodAssoc (V d a.pos) (V d b.pos) (V d c.pos)).prodCongr
    (Equiv.prodAssoc (V d c.neg) (V d b.neg) (V d a.neg)).symm

theorem sorted (a b c : Sector n) (f : Matrix (VX d a) X K) (g : Matrix (VX d b) Y K)
    (h : Matrix (VX d c) Z K) :
    pack T ρ a (b*c) * (f ⊗ₖ (pack T ρ b c * (g ⊗ₖ h))) *
      Rep.shift K (Equiv.prodAssoc X Y Z) = Rep.shift K (regroup d a b c) *
        (pack T ρ (a*b) c * ((pack T ρ a b * (f ⊗ₖ g)) ⊗ₖ h)) := by
  have h0 : pack T ρ a (b*c) * (1 ⊗ₖ pack T ρ b c) *
      Rep.shift K (Equiv.prodAssoc (VX d a) (VX d b) (VX d c)) =
      Rep.shift K (regroup d a b c) * (pack T ρ (a*b) c * (pack T ρ a b ⊗ₖ 1)) :=
    Rep.sorted_assoc T (act ρ a.neg) (act ρ b.pos) (act ρ b.neg) (act ρ c.pos)
      (V d a.pos) (V d c.neg)
  have hh := congrArg (fun M => M * ((f ⊗ₖ g) ⊗ₖ h)) h0
  rw [Matrix.mul_assoc,← Rep.assoc_natural,← Matrix.mul_assoc,
    Matrix.mul_assoc (pack T ρ a (b*c)),← Matrix.mul_kronecker_mul,Matrix.one_mul] at hh
  rw [Matrix.mul_assoc (Rep.shift K _),Matrix.mul_assoc (pack T ρ (a*b) c),
    ← Matrix.mul_kronecker_mul,Matrix.one_mul] at hh
  exact hh

theorem associators :
    ((A.tensor B).tensor C).Map (A.tensor (B.tensor C)) (Rep.shift K (Equiv.prodAssoc X Y Z)) ∧
    (A.tensor (B.tensor C)).Map ((A.tensor B).tensor C) (Rep.shift K (Equiv.prodAssoc X Y Z).symm) := by
  apply coherent (Equiv.prodAssoc X Y Z) (Equiv.prodAssoc A.index B.index C.index)
  rintro ⟨⟨i,j⟩,k⟩
  let a := A.shape i
  let b := B.shape j
  let c := C.shape k
  refine ⟨regroup d a b c,?_,?_,sorted a b c (A.read i) (B.read j) (C.read k)⟩
  · exact sideMap (a:=(a*b)*c) (b:=a*(b*c))
      (e:=Equiv.prodAssoc _ _ _) (f:=(Equiv.prodAssoc _ _ _).symm)
      (Plain.assoc a.pos b.pos c.pos) (Plain.assoc c.neg b.neg a.neg)
  · exact sideMap (a:=a*(b*c)) (b:=(a*b)*c)
      (e:=(Equiv.prodAssoc _ _ _).symm) (f:=Equiv.prodAssoc _ _ _)
      (Plain.assoc' a.pos b.pos c.pos) (Plain.assoc' c.neg b.neg a.neg)

theorem Map.assoc :
    ((A.tensor B).tensor C).Map (A.tensor (B.tensor C)) (Rep.shift K (Equiv.prodAssoc X Y Z)) :=
  (associators A B C).1

theorem Map.assoc' :
    (A.tensor (B.tensor C)).Map ((A.tensor B).tensor C) (Rep.shift K (Equiv.prodAssoc X Y Z).symm) :=
  (associators A B C).2

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Unit and one-strand sector splittings -/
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

theorem crossing_unit' :
    crossing P (unit K J) T = shift K (Equiv.prodComm X Unit) := by
  ext ⟨u,x⟩ ⟨v,z⟩
  have h := congrArg (fun j => P j x v) T.counit_r
  simpa only [cross_entry,unit_apply,Matrix.smul_apply,Matrix.one_apply,
    shift,Equiv.prodComm_apply,Matrix.of_apply,Prod.mk.injEq,Subsingleton.elim u z,
    Prod.swap_prod_mk,one_mul,true_and,and_true,ite_true,smul_eq_mul,mul_one,map_sum,map_smul,map_one,
    Matrix.sum_apply] using h

def singleton (K : Type*) [Field K] : Matrix (Unit × Unit) Unit K :=
  shift K (Equiv.prodPUnit Unit).symm

theorem sort_unit_left (f : Matrix (X × Y) Z K) :
    f * shift K (Equiv.punitProd Z) =
    shift K ((Equiv.punitProd X).prodCongr (Equiv.prodPUnit Y)) *
      (pack Unit Y (crossing (dual (unit K J)) P T) * (singleton K ⊗ₖ f)) := by
  ext ⟨x,y⟩ ⟨⟨⟩,z⟩
  rw [dunit,crossing_unit,mul_shift,shift_mul]
  erw [pack_mul (shift K (Equiv.prodComm Unit X)) _ _ () () x y]
  simp [singleton,shift,Equiv.punitProd,Equiv.prodPUnit]

theorem sort_unit_right (f : Matrix (X × Y) Z K) :
    f * shift K (Equiv.prodPUnit Z) =
    shift K ((Equiv.prodPUnit X).prodCongr (Equiv.punitProd Y)) *
      (pack X Unit (crossing (dual Q) (unit K J) T) * (f ⊗ₖ singleton K)) := by
  ext ⟨x,y⟩ ⟨z,⟨⟩⟩
  rw [crossing_unit',mul_shift,shift_mul]
  erw [pack_mul (shift K (Equiv.prodComm Y Unit)) _ _ x y () ()]
  simp [singleton,shift,Equiv.punitProd,Equiv.prodPUnit]
end Rep
namespace BraidClosure.Grid
open Pos Sector
variable {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
variable (hs : Function.Involutive (antipode K (A:=J)))

def plus (p : Pos n) : Grid ρ T hs (V d p) :=
  (single T ρ hs ⟨p,1⟩).pull (Equiv.prodPUnit (V d p)).symm

def minus (p : Pos n) : Grid ρ T hs (V d p) :=
  (single T ρ hs ⟨1,p⟩).pull (Equiv.punitProd (V d p)).symm

abbrev empty : Grid ρ T hs Unit := plus T ρ hs 1

theorem empty_read (u : Unit) : (empty T ρ hs).read u = Rep.singleton K :=
  Matrix.one_mul _

theorem empty_embed (u : Unit) : (empty T ρ hs).embed u = (Rep.singleton K)ᵀ := by
  rw [Rep.singleton,Rep.shift_transpose]
  exact Matrix.mul_one _

end BraidClosure.Grid
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Both unitors are signed maps in each direction -/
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


theorem unitLeft :
    ((empty T ρ hs).tensor A).Map A (Rep.shift K (Equiv.punitProd X)) ∧
    A.Map ((empty T ρ hs).tensor A) (Rep.shift K (Equiv.punitProd X).symm) := by
  apply coherent _ (Equiv.punitProd A.index)
  rintro ⟨⟨⟩,i⟩
  let a := A.shape i
  let e := Equiv.punitProd (V d a.pos)
  let f := Equiv.prodPUnit (V d a.neg)
  refine ⟨e.prodCongr f,?_,?_,?_⟩
  · exact sideMap (d:=d) (a:=1*a) (b:=a) (e:=e) (f:=f)
      (Plain.left a.pos) (Plain.right' a.neg)
  · exact sideMap (d:=d) (a:=a) (b:=1*a) (e:=e.symm) (f:=f.symm)
      (Plain.left' a.pos) (Plain.right a.neg)
  have h := Rep.sort_unit_left T (act ρ a.pos) (A.read i)
  rw [← empty_read T ρ hs ()] at h
  exact h

theorem unitRight :
    (A.tensor (empty T ρ hs)).Map A (Rep.shift K (Equiv.prodPUnit X)) ∧
    A.Map (A.tensor (empty T ρ hs)) (Rep.shift K (Equiv.prodPUnit X).symm) := by
  apply coherent _ (Equiv.prodPUnit A.index)
  rintro ⟨i,⟨⟩⟩
  let a := A.shape i
  let e := Equiv.prodPUnit (V d a.pos)
  let f := Equiv.punitProd (V d a.neg)
  refine ⟨e.prodCongr f,?_,?_,?_⟩
  · exact sideMap (d:=d) (a:=a*1) (b:=a) (e:=e) (f:=f)
      (Plain.right a.pos) (Plain.left' a.neg)
  · exact sideMap (d:=d) (a:=a) (b:=a*1) (e:=e.symm) (f:=f.symm)
      (Plain.right' a.pos) (Plain.left a.neg)
  have h := Rep.sort_unit_right T (act ρ a.neg) (A.read i)
  rw [← empty_read T ρ hs ()] at h
  exact h

theorem Map.left : ((empty T ρ hs).tensor A).Map A (Rep.shift K (Equiv.punitProd X)) :=
  (A.unitLeft).1

theorem Map.left' : A.Map ((empty T ρ hs).tensor A) (Rep.shift K (Equiv.punitProd X).symm) :=
  (A.unitLeft).2

theorem Map.right : (A.tensor (empty T ρ hs)).Map A (Rep.shift K (Equiv.prodPUnit X)) :=
  (A.unitRight).1

theorem Map.right' : A.Map (A.tensor (empty T ρ hs)) (Rep.shift K (Equiv.prodPUnit X).symm) :=
  (A.unitRight).2

variable {A B C D}
theorem Map.change {e : X ≃ Y} {f : W ≃ Z} {M : Matrix Z Y K}
    (he : A.Map B (Rep.shift K e)) (hf : C.Map D (Rep.shift K f.symm)) (h : B.Map C M) :
    A.Map D (M.submatrix f e) := by
  have hm : M.submatrix f e = Rep.shift K f.symm * M * Rep.shift K e := by
    ext x y
    rw [Rep.mul_shift,Rep.shift_mul]; rfl
  rw [hm]
  exact he.trans (h.trans hf)

theorem Map.shifts {e : X ≃ Y} {f : Z ≃ W}
    (he : A.Map B (Rep.shift K e)) (hf : C.Map D (Rep.shift K f)) :
    (A.tensor C).Map (B.tensor D) (Rep.shift K (e.prodCongr f)) := by
  rw [Rep.shift_prod]
  exact he.prod hf

theorem Map.seq {e : X ≃ Y} {f : Y ≃ Z} (he : A.Map B (Rep.shift K e))
    (hf : B.Map C (Rep.shift K f)) : A.Map C (Rep.shift K (e.trans f)) := by
  rw [Rep.shift_trans]; exact he.trans hf

theorem Map.refl (A : Grid ρ T hs X) : A.Map A (Rep.shift K (Equiv.refl X)) := by
  have h : Rep.shift K (Equiv.refl X) = 1 := by ext i j; simp [Rep.shift,Matrix.one_apply]
  rw [h]
  exact .id _

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Single-sector presentations of the elementary signed tensor pairs -/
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

theorem pack_pp :
    pack X Unit (crossing (dual (unit K J)) Q T) *
      (shift K (Equiv.prodPUnit X).symm ⊗ₖ shift K (Equiv.prodPUnit Y).symm) =
      shift K ((Equiv.refl (X × Y)).prodCongr (Equiv.punitProd Unit)).symm *
        shift K (Equiv.prodPUnit (X × Y)).symm := by
  ext ⟨⟨x,y⟩,⟨⟩,⟨⟩⟩ ⟨a,b⟩
  rw [dunit,crossing_unit,pack_mul,mul_shift]
  simp [shift,Equiv.prodPUnit,Equiv.punitProd,ite_and] <;> split_ifs <;> rfl

theorem pack_pm :
    pack X Y (crossing (dual (unit K J)) (unit K J) T) *
      (shift K (Equiv.prodPUnit X).symm ⊗ₖ shift K (Equiv.punitProd Y).symm) =
      shift K ((Equiv.prodPUnit X).prodCongr (Equiv.prodPUnit Y)).symm := by
  ext ⟨⟨x,⟨⟩⟩,y,⟨⟩⟩ ⟨a,b⟩
  rw [dunit,crossing_unit,pack_mul]
  simp [shift,Equiv.prodPUnit,Equiv.punitProd,ite_and] <;> split_ifs <;> rfl

theorem pack_mp :
    pack Unit Unit (crossing (dual Q) P T) *
      (shift K (Equiv.punitProd Y).symm ⊗ₖ shift K (Equiv.prodPUnit X).symm) =
      shift K ((Equiv.punitProd X).prodCongr (Equiv.punitProd Y)).symm *
        crossing (dual Q) P T := by
  ext ⟨⟨⟨⟩,x⟩,⟨⟩,y⟩ ⟨a,b⟩
  rw [pack_mul,shift_mul]
  simp [shift,Equiv.prodPUnit,Equiv.punitProd,mul_ite]

theorem plus_entry (f : Matrix X Y K) :
    shift K (Equiv.prodPUnit X).symm * f * shift K (Equiv.prodPUnit Y) =
      f ⊗ₖ (1 : Matrix Unit Unit K) := by
  ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  rw [mul_shift,shift_mul]
  simp [Equiv.prodPUnit]

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Elementary changes of presentation are signed maps in both directions -/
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


theorem aligned (i : A.index) (j : B.index)
    (hi : ∀ i', i'=i) (hj : ∀ j', j'=j)
    (l : VX d (A.shape i) ≃ VX d (B.shape j))
    (f : Matrix Y X K) (g : Matrix X Y K)
    (hp : Good ρ T hs (x:=A.shape i) (y:=B.shape j) (Rep.shift K l))
    (hn : Good ρ T hs (x:=B.shape j) (y:=A.shape i) (Rep.shift K l.symm))
    (hfg : f*g=1) (he : A.read i = Rep.shift K l.symm * (B.read j * f)) :
    A.Map B f ∧ B.Map A g := by
  constructor
  · apply by_read
    intro s
    rw [hj s]
    refine ⟨i,_,hp,?_⟩
    rw [he,← Matrix.mul_assoc,show Rep.shift K l * Rep.shift K l.symm = 1 from
      Rep.shift_shift l.symm,Matrix.one_mul]
  · apply by_read
    intro s
    rw [hi s]
    refine ⟨j,_,hn,?_⟩
    rw [he,Matrix.mul_assoc,Matrix.mul_assoc,hfg,Matrix.mul_one]

variable (ρ T hs)
theorem pp (x y : Pos n) :
    ((plus T ρ hs x).tensor (plus T ρ hs y)).Map (plus T ρ hs (x*y)) (1 : Matrix (V d x × V d y) (V d x × V d y) K) ∧
    (plus T ρ hs (x*y)).Map ((plus T ρ hs x).tensor (plus T ρ hs y)) (1 : Matrix (V d x × V d y) (V d x × V d y) K) := by
  let a : Sector n := ⟨x,1⟩ * ⟨y,1⟩
  let b : Sector n := ⟨x*y,1⟩
  let e := Equiv.refl (V d (x*y))
  let f := Equiv.punitProd Unit
  apply aligned ((plus T ρ hs x).tensor (plus T ρ hs y)) (plus T ρ hs (x*y)) ((),()) () (fun _ => rfl) (fun _ => rfl) (e.prodCongr f) _ _
  · apply sideMap (a:=a) (b:=b) (e:=e) (f:=f)
    · have h : Rep.shift K e = 1 := by ext i j; simp [e,Rep.shift,Matrix.one_apply]
      rw [h]; exact .id _
    exact .left' 1
  · apply sideMap (a:=b) (b:=a) (e:=e.symm) (f:=f.symm)
    · have h : Rep.shift K e.symm = 1 := by ext i j; simp [e,Rep.shift,Matrix.one_apply]
      rw [h]; exact .id _
    exact .left 1
  · exact Matrix.one_mul _
  simp only [tensor,plus,pull,single,Matrix.one_mul,Matrix.mul_one]
  exact Rep.pack_pp T (act ρ y) (X:=V d x)

theorem pm (x y : Pos n) :
    ((plus T ρ hs x).tensor (minus T ρ hs y)).Map (single T ρ hs ⟨x,y⟩) 1 ∧
    (single T ρ hs ⟨x,y⟩).Map ((plus T ρ hs x).tensor (minus T ρ hs y)) 1 := by
  let a : Sector n := ⟨x,1⟩ * ⟨1,y⟩
  let b : Sector n := ⟨x,y⟩
  let e := Equiv.prodPUnit (V d x)
  let f := Equiv.prodPUnit (V d y)
  apply aligned ((plus T ρ hs x).tensor (minus T ρ hs y)) (single T ρ hs ⟨x,y⟩) ((),()) () (fun _ => rfl) (fun _ => rfl) (e.prodCongr f) _ _
  · exact sideMap (d:=d) (a:=a) (b:=b) (e:=e) (f:=f) (.right x) (.right' y)
  · exact sideMap (d:=d) (a:=b) (b:=a) (e:=e.symm) (f:=f.symm) (.right' x) (.right y)
  · exact Matrix.one_mul _
  simp only [tensor,plus,minus,pull,single,Matrix.one_mul,Matrix.mul_one]
  exact Rep.pack_pm T (X:=V d x) (Y:=V d y)

theorem mp (x y : Pos n) :
    ((minus T ρ hs y).tensor (plus T ρ hs x)).Map (single T ρ hs ⟨x,y⟩)
      (Rep.crossing (Rep.dual (act ρ y)) (act ρ x) T) ∧
    (single T ρ hs ⟨x,y⟩).Map ((minus T ρ hs y).tensor (plus T ρ hs x))
      (Rep.flipOut T (act ρ x) (act ρ y) hs) := by
  let a : Sector n := ⟨1,y⟩ * ⟨x,1⟩
  let b : Sector n := ⟨x,y⟩
  let e := Equiv.punitProd (V d x)
  let f := Equiv.punitProd (V d y)
  apply aligned ((minus T ρ hs y).tensor (plus T ρ hs x)) (single T ρ hs ⟨x,y⟩) ((),()) () (fun _ => rfl) (fun _ => rfl) (e.prodCongr f) _ _
  · exact sideMap (d:=d) (a:=a) (b:=b) (e:=e) (f:=f) (.left x) (.left' y)
  · exact sideMap (d:=d) (a:=b) (b:=a) (e:=e.symm) (f:=f.symm) (.left' x) (.left y)
  · exact Rep.inverse_cross T _ _ hs
  simp only [tensor,plus,minus,pull,single,Matrix.one_mul,Matrix.mul_one]
  exact Rep.pack_mp T (act ρ x) (act ρ y)

theorem posMap {x y : Pos n} {f : Mat d K x y} (hf : Positive ρ T f) :
    (plus T ρ hs x).Map (plus T ρ hs y) f := by
  intro i j
  have h := Signed.sides (x:=⟨x,1⟩) (y:=⟨y,1⟩) hs hf (Plain.id 1).pos
  have hh := Good.one h
  simp only [plus,pull,single,Matrix.one_mul,Matrix.mul_one,Equiv.symm_symm]
  erw [Rep.plus_entry f]
  simpa only [Matrix.transpose_one] using hh

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
