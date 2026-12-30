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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Sector
public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Cross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Finite splittings into signed sectors -/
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

structure Grid (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive S) (X : Type) [Fintype X] [DecidableEq X] where
  index : Type
  [fin : Fintype index]
  shape : index → Sector n
  embed : ∀ i, Matrix X (VX d (shape i)) K
  read : ∀ i, Matrix (VX d (shape i)) X K
  total : ∑ i, embed i * read i = 1
  valid : ∀ i j, Good ρ T hs (read j * embed i)

attribute [instance] Grid.fin

namespace Grid
variable {ρ T} {hs : Function.Involutive (antipode K (A:=J))}
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (A : Grid ρ T hs X) (B : Grid ρ T hs Y) (C : Grid ρ T hs Z) (D : Grid ρ T hs W)

def Map (f : Matrix Y X K) : Prop :=
  ∀ i j, Good ρ T hs (B.read j * f * A.embed i)

theorem Map.id : A.Map A 1 := by
  intro i j
  rw [Matrix.mul_one]
  exact A.valid i j

theorem Map.zero : A.Map B 0 := by
  intro i j
  rw [Matrix.mul_zero,Matrix.zero_mul]
  exact .zero

theorem Map.add {A : Grid ρ T hs X} {B : Grid ρ T hs Y} {f g : Matrix Y X K}
    (hf : A.Map B f) (hg : A.Map B g) : A.Map B (f + g) := by
  intro i j
  rw [Matrix.mul_add,Matrix.add_mul]
  exact .add (hf i j) (hg i j)

theorem Map.sum {ι : Type*} [Fintype ι] {f : ι → Matrix Y X K}
    (h : ∀ i, A.Map B (f i)) : A.Map B (∑ i, f i) := by
  intro i j
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  exact Good.sum _ fun k => h k i j

variable {A B C D}
theorem Map.trans [CharZero K] [∀ i, NeZero (d i)] {f : Matrix Y X K} {g : Matrix Z Y K}
    (hf : A.Map B f) (hg : B.Map C g) : A.Map C (g*f) := by
  intro i k
  have ht := Good.sum _ fun j => (hf i j).trans (hg j k)
  have he : ∑ j, (C.read k * g * B.embed j) * (B.read j * f * A.embed i) =
      C.read k * (g*f) * A.embed i := by
    calc
      _ = C.read k * g * (∑ j, B.embed j * B.read j) * f * A.embed i := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [B.total,Matrix.mul_one,Matrix.mul_assoc (C.read k)]
  rw [← he]
  exact ht

theorem Map.trace [CharZero K] {f : Matrix X X K} (hf : A.Map A f)
    {Allowed : K → Prop} (h : Closures ρ T Allowed) :
    Allowed f.trace := by
  have he : f.trace = ∑ i, (A.read i * f * A.embed i).trace := by
    conv_lhs => rw [← Matrix.one_mul f,← A.total,Matrix.sum_mul,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [he]
  exact Closures.sum T ρ h _ fun i => (hf i i).trace h

variable (ρ T hs)
def single (x : Sector n) : Grid ρ T hs (VX d x) where
  index := Unit
  shape _ := x
  embed _ := 1
  read _ := 1
  total := by simp
  valid _ _ := by rw [Matrix.one_mul]; exact .id _

variable {ρ T hs}
theorem singleMap {x y : Sector n} {f : Lin d K x y} (hf : Good ρ T hs f) :
    (single T ρ hs x).Map (single T ρ hs y) f := by
  intro i j
  simpa only [single,Matrix.one_mul,Matrix.mul_one] using hf

variable (A)
def pull (e : Y ≃ X) : Grid ρ T hs Y where
  index := A.index
  shape := A.shape
  embed i := Rep.shift K e.symm * A.embed i
  read i := A.read i * Rep.shift K e
  total := by
    calc
      _ = Rep.shift K e.symm * (∑ i, A.embed i * A.read i) * Rep.shift K e := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [A.total,Matrix.mul_one,Rep.shift_shift]
  valid i j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Rep.shift K e),
      show Rep.shift K e * Rep.shift K e.symm = 1 from Rep.shift_shift e.symm,Matrix.one_mul]
    exact A.valid i j

theorem Map.pull (e : Y ≃ X) : (A.pull e).Map A (Rep.shift K e) := by
  intro i j
  simpa only [Grid.pull,Matrix.mul_assoc,← Matrix.mul_assoc (Rep.shift K e),
    show Rep.shift K e * Rep.shift K e.symm = 1 from Rep.shift_shift e.symm,Matrix.one_mul]
    using A.valid i j

theorem Map.pull' (e : Y ≃ X) : A.Map (A.pull e) (Rep.shift K e.symm) := by
  intro i j
  change Good ρ T hs (A.read j * Rep.shift K e * Rep.shift K e.symm * A.embed i)
  rw [Matrix.mul_assoc (A.read j),show Rep.shift K e * Rep.shift K e.symm = 1 from
    Rep.shift_shift e.symm,Matrix.mul_one]
  exact A.valid i j

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Distributive tensor product of sector splittings -/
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

def tensor : Grid ρ T hs (X × Y) where
  index := A.index × B.index
  shape u := A.shape u.1 * B.shape u.2
  embed u := (A.embed u.1 ⊗ₖ B.embed u.2) * unpack T ρ hs (A.shape u.1) (B.shape u.2)
  read u := pack T ρ (A.shape u.1) (B.shape u.2) * (A.read u.1 ⊗ₖ B.read u.2)
  total := by
    calc
      _ = (∑ i, A.embed i * A.read i) ⊗ₖ (∑ j, B.embed j * B.read j) := by
        simp only [Fintype.sum_prod_type,Matrix.mul_assoc,
          ← Matrix.mul_assoc (unpack T ρ hs _ _),unpack_pack,Matrix.one_mul,
          ← Matrix.mul_kronecker_mul]
        ext ⟨x,y⟩ ⟨z,w⟩
        simp only [Matrix.sum_apply,Matrix.kronecker_apply]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ = _ := by rw [A.total,B.total,Matrix.one_kronecker_one]
  valid i j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc]
    exact (A.valid _ _).prod (B.valid _ _)

variable {A B C D}
theorem Map.prod {f : Matrix Y X K} {g : Matrix W Z K}
    (hf : A.Map B f) (hg : C.Map D g) :
    (A.tensor C).Map (B.tensor D) (f ⊗ₖ g) := by
  rintro ⟨i,j⟩ ⟨u,v⟩
  have h := (hf i u).prod (hg j v)
  simp only [Matrix.mul_kronecker_mul,Matrix.mul_assoc] at h
  simpa only [tensor,Matrix.mul_assoc] using h

theorem Map.tensorLeft {f : Matrix Y X K} (hf : A.Map B f) (C : Grid ρ T hs Z) :
    (C.tensor A).Map (C.tensor B) (1 ⊗ₖ f) := (Map.id C).prod hf

theorem Map.tensorRight {f : Matrix Y X K} (hf : A.Map B f) (C : Grid ρ T hs Z) :
    (A.tensor C).Map (B.tensor C) (f ⊗ₖ 1) := hf.prod (Map.id C)

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Coherence of sorting with the associator -/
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


theorem shift_transpose (e : X ≃ Y) : (shift K e)ᵀ = shift K e.symm := by
  ext x y
  simp [shift,Equiv.eq_symm_apply,eq_comm]

theorem dual_pair_entry (g : J) (x a : X) (y b : Y) :
    dual (pair P Q) g (x,y) (a,b) = pair (dual Q) (dual P) g (y,x) (b,a) := by
  have h := congrArg (fun M => M (y,x) (a,b)) (reverse P Q g)
  rw [mul_shift,shift_mul] at h
  exact h.symm

theorem neg_hex (x a : X) (y b : Y) (z c : Z) :
    crossing (dual (pair P Q)) R T (z,x,y) ((a,b),c) =
      ∑ u, crossing (dual Q) R T (z,y) (b,u) * crossing (dual P) R T (u,x) (a,c) := by
  rw [← cross_pair_left,cross_entry,cross_entry]
  simp only [dual_pair_entry]

theorem sorted_assoc (E : J →ₐ[K] Matrix I I K) (X O : Type)
    [Fintype X] [Fintype O] [DecidableEq X] [DecidableEq O] :
    pack X (O × W) (crossing (dual Q) (pair R E) T) *
      (1 ⊗ₖ pack Z O (crossing (dual U) E T)) *
      shift K (Equiv.prodAssoc (X × Y) (Z × W) (I × O)) =
    shift K ((Equiv.prodAssoc X Z I).prodCongr (Equiv.prodAssoc O W Y).symm) *
      (pack (X × Z) O (crossing (dual (pair U Q)) E T) *
        (pack X W (crossing (dual Q) R T) ⊗ₖ 1)) := by
  ext ⟨⟨x,z,i⟩,⟨o,w⟩,y⟩ ⟨⟨⟨a,b⟩,c,d⟩,j,q⟩
  rw [mul_shift,shift_mul]
  simp only [Equiv.prodAssoc_apply,Equiv.prodCongr_symm,Equiv.symm_symm,
    Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,pack_mul,Matrix.kronecker_apply]
  erw [pack_mul (crossing (dual (pair U Q)) E T) _ _ (x,z) (w,y) i o]
  by_cases hx : x = a <;> by_cases ho : o = q
  · subst a; subst q
    simp [pack,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,
      neg_hex,cross_pair_right,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  all_goals simp [pack,Fintype.sum_prod_type,Matrix.one_apply,hx,ho]

variable {L : Type} [Fintype L] [DecidableEq L]

theorem assoc_natural (f : Matrix X Z K) (g : Matrix Y W K) (h : Matrix I O K) :
    (f ⊗ₖ (g ⊗ₖ h)) * shift K (Equiv.prodAssoc Z W O) =
      shift K (Equiv.prodAssoc X Y I) * ((f ⊗ₖ g) ⊗ₖ h) := by
  ext ⟨x,y,i⟩ ⟨⟨z,w⟩,o⟩
  rw [mul_shift,shift_mul]
  exact (mul_assoc _ _ _).symm

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Change of brackets checked on separate positive and negative sectors -/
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

variable {A B C D}

theorem sideMap {a b : Sector n} {e : V d a.pos ≃ V d b.pos} {f : V d a.neg ≃ V d b.neg}
    (hp : Plain ρ T (x:=a.pos) (y:=b.pos) (Rep.shift K e))
    (hn : Plain ρ T (x:=b.neg) (y:=a.neg) (Rep.shift K f.symm)) :
    Good ρ T hs (x:=a) (y:=b) (Rep.shift K (e.prodCongr f)) := by
  have h := Signed.sides (x:=a) (y:=b) hs hp.pos hn.pos
  rw [Rep.shift_transpose,Equiv.symm_symm] at h
  rw [Rep.shift_prod]
  exact .one h

theorem by_read {f : Matrix Y X K}
    (h : ∀ j, ∃ (i : A.index) (g : Lin d K (A.shape i) (B.shape j)),
      Good ρ T hs g ∧ B.read j * f = g * A.read i) : A.Map B f := by
  intro s j
  obtain ⟨i,g,hg,he⟩ := h j
  rw [he,Matrix.mul_assoc]
  exact (A.valid s i).trans hg

theorem coherent (e : X ≃ Y) (p : A.index ≃ B.index)
    (h : ∀ i, ∃ l : VX d (A.shape i) ≃ VX d (B.shape (p i)),
      Good ρ T hs (x:=A.shape i) (y:=B.shape (p i)) (Rep.shift K l) ∧
      Good ρ T hs (x:=B.shape (p i)) (y:=A.shape i) (Rep.shift K l.symm) ∧
      B.read (p i) * Rep.shift K e = Rep.shift K l * A.read i) :
    A.Map B (Rep.shift K e) ∧ B.Map A (Rep.shift K e.symm) := by
  constructor
  · apply by_read
    intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    obtain ⟨l,hp,_,he⟩ := h i
    exact ⟨i,_,hp,he⟩
  apply by_read
  intro i
  obtain ⟨l,_,hn,he⟩ := h i
  refine ⟨p i,_,hn,?_⟩
  have h1 := congrArg (fun M => Rep.shift K l.symm * M * Rep.shift K e.symm) he
  rw [Matrix.mul_assoc (Rep.shift K l.symm) (B.read (p i) * Rep.shift K e),
    Matrix.mul_assoc (B.read (p i)),show Rep.shift K e * Rep.shift K e.symm = 1 from
      Rep.shift_shift e.symm,Matrix.mul_one,← Matrix.mul_assoc (Rep.shift K l.symm) (Rep.shift K l),
      Rep.shift_shift,Matrix.one_mul] at h1
  exact h1.symm

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
