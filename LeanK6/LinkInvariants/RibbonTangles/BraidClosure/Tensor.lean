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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Dual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 160000

/-! # Tensor, evaluation and coevaluation on sector splittings -/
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
theorem Map.compress {A A' : Grid ρ T hs X}
    (h : (A.tensor A').Map (empty T ρ hs) (Rep.down K X)) (C : Grid ρ T hs Z) :
    (A.tensor (A'.tensor C)).Map C (Rep.compress K X Z) :=
  (Map.assoc' A A' C).trans ((h.tensorRight C).trans (Map.left C))

theorem Map.expand {A A' : Grid ρ T hs X}
    (h : (empty T ρ hs).Map (A.tensor A') (Rep.up K X)) (C : Grid ρ T hs Z) :
    C.Map (A.tensor (A'.tensor C)) (Rep.expand K X Z) :=
  (Map.left' C).trans ((h.tensorRight C).trans (Map.assoc A A' C))

theorem Map.eat {B B' : Grid ρ T hs Y}
    (h : (B.tensor B').Map (empty T ρ hs) (Rep.down K Y)) (A : Grid ρ T hs X)
    (C : Grid ρ T hs Z) :
    ((A.tensor B).tensor (B'.tensor C)).Map (A.tensor C) (Rep.eat K X Y Z) :=
  (Map.assoc A B (B'.tensor C)).trans ((h.compress C).tensorLeft A)

theorem Map.plant {B B' : Grid ρ T hs Y}
    (h : (empty T ρ hs).Map (B.tensor B') (Rep.up K Y)) (A : Grid ρ T hs X)
    (C : Grid ρ T hs Z) :
    (A.tensor C).Map ((A.tensor B).tensor (B'.tensor C)) (Rep.plant K X Y Z) :=
  ((h.expand C).tensorLeft A).trans (Map.assoc' A B (B'.tensor C))

variable {A A' : Grid ρ T hs X} {B B' : Grid ρ T hs Y}

theorem Map.cap (h : (A.tensor A').Map (empty T ρ hs) (Rep.down K X))
    (k : (B.tensor B').Map (empty T ρ hs) (Rep.down K Y)) :
    ((A.tensor B).tensor (B'.tensor A')).Map (empty T ρ hs) (Rep.traceOut K X Y) := by
  rw [Rep.trace_eat]; exact (k.eat A A').trans h

theorem Map.cup (h : (empty T ρ hs).Map (A.tensor A') (Rep.up K X))
    (k : (empty T ρ hs).Map (B.tensor B') (Rep.up K Y)) :
    (empty T ρ hs).Map ((A.tensor B).tensor (B'.tensor A')) (Rep.traceIn K Y X) := by
  rw [Rep.trace_plant]; exact h.trans (k.plant A A')

theorem Duality.tensor (ha : A.Duality A') (hb : B.Duality B') :
    (A.tensor B).Duality ((B'.tensor A').pull (Equiv.prodComm X Y)) := by
  let e := Equiv.prodComm X Y
  have h := Map.pull (B'.tensor A') e
  have h' := Map.pull' (B'.tensor A') e
  constructor
  · rw [← Rep.trace_up]
    exact (ha.up.cup hb.up).trans (h'.tensorLeft _)
  · have hk := (h.tensorLeft (A.tensor B)).trans (ha.down.cap hb.down)
    simpa only [Rep.traceOut,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      show Rep.shift K (Equiv.prodComm Y X) * Rep.shift K e = 1 from Rep.shift_shift e,
      Matrix.one_kronecker_one] using hk
  · have hk := (hb.up'.cup ha.up').trans (h'.tensorRight (A.tensor B))
    simpa only [Rep.traceIn,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      Rep.shift_shift,Matrix.one_kronecker_one,Matrix.one_mul,e] using hk
  · rw [← Rep.trace_down]; exact (h.tensorRight _).trans (hb.down'.cap ha.down')

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Matrix units for finite sums, and decomposition of the cups and caps -/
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]


theorem inj_drop (i : ι) (f : Matrix X (Σ j, D j) K) (x : X) (u : D i) :
    (f * inj K D i) x u = f x ⟨i,u⟩ := by
  simp [Matrix.mul_apply,inj]

theorem inj_keep (i : ι) (f : Matrix (Σ j, D j) X K) (x : X) (u : D i) :
    ((inj K D i)ᵀ * f) u x = f ⟨i,u⟩ x := by
  simp [Matrix.mul_apply,inj]

theorem proj_inj (i : ι) : (inj K D i)ᵀ * inj K D i = 1 := by
  ext u v; rw [inj_drop]; simp [inj,Matrix.one_apply,eq_comm]

theorem proj_inj_ne {i j : ι} (h : i ≠ j) : (inj K D i)ᵀ * inj K D j = 0 := by
  ext u v; rw [inj_keep]; simp [inj,h]

theorem inj_total : ∑ i, inj K D i * (inj K D i)ᵀ = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : i = j
    · subst j; simp [Matrix.mul_apply,inj,Matrix.one_apply]
    simp [Matrix.mul_apply,inj,h,Ne.symm h]
  intro k _ hk
  simp [Matrix.mul_apply,inj,hk.symm]

theorem down_sum :
    down K (Σ i, D i) = ∑ i, down K (D i) * ((inj K D i)ᵀ ⊗ₖ (inj K D i)ᵀ) := by
  ext u ⟨⟨i,x⟩,⟨j,y⟩⟩
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : i = j
    · subst j; simp [Matrix.mul_apply,Fintype.sum_prod_type,down,inj,Matrix.one_apply,eq_comm]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,down,inj,h,Ne.symm h]
  intro k _ hk
  simp [Matrix.mul_apply,down,inj,hk.symm]

theorem up_sum :
    up K (Σ i, D i) = ∑ i, (inj K D i ⊗ₖ inj K D i) * up K (D i) := by
  rw [up,down_sum,Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.transpose_mul]; rfl

end Rep
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Additive completion of the signed tangle calculus -/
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

open Rep

def direct (F : ∀ i, Grid ρ T hs (H i)) : Grid ρ T hs (Σ i,H i) where
  index := Σ i, (F i).index
  shape := fun u => (F u.1).shape u.2
  embed := fun u => inj K H u.1 * (F u.1).embed u.2
  read := fun u => (F u.1).read u.2 * (inj K H u.1)ᵀ
  total := by
    rw [Fintype.sum_sigma,← inj_total (D:=H) (K:=K)]
    apply Finset.sum_congr rfl; intro i _
    calc
      _ = inj K H i * (∑ j, (F i).embed j * (F i).read j) * (inj K H i)ᵀ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [(F i).total, Matrix.mul_one]
  valid := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    dsimp
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inj K H j)ᵀ]
    by_cases h : j = i
    · subst j; rw [proj_inj,Matrix.one_mul]; exact (F i).valid x y
    rw [proj_inj_ne h,Matrix.zero_mul,Matrix.mul_zero]; exact .zero

theorem Map.inj (F : ∀ i, Grid ρ T hs (H i)) (i : ι) :
    (F i).Map (direct F) (Rep.inj K H i) := by
  rintro x ⟨j,y⟩
  change Good ρ T hs (((F j).read y * (Rep.inj K H j)ᵀ) * Rep.inj K H i * (F i).embed x)
  rw [Matrix.mul_assoc (F j |>.read y)]
  by_cases h : j = i
  · subst j; rw [proj_inj,Matrix.mul_one]; exact (F i).valid x y
  rw [proj_inj_ne h,Matrix.mul_zero,Matrix.zero_mul]; exact .zero

theorem Map.proj (F : ∀ i, Grid ρ T hs (H i)) (i : ι) :
    (direct F).Map (F i) (Rep.inj K H i)ᵀ := by
  rintro ⟨j,x⟩ y
  change Good ρ T hs ((F i).read y * (Rep.inj K H i)ᵀ * (Rep.inj K H j * (F j).embed x))
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Rep.inj K H i)ᵀ]
  by_cases h : i = j
  · subst j; rw [proj_inj,Matrix.one_mul]; exact (F i).valid x y
  rw [proj_inj_ne h,Matrix.zero_mul,Matrix.mul_zero]; exact .zero

theorem Duality.direct {F G : ∀ i, Grid ρ T hs (H i)} (h : ∀ i,(F i).Duality (G i)) :
    (Grid.direct F).Duality (Grid.direct G) := by
  constructor
  · rw [up_sum]
    exact Map.sum _ _ fun i => (h i).up.trans ((Map.inj F i).prod (Map.inj G i))
  · rw [down_sum]
    exact Map.sum _ _ fun i => ((Map.proj F i).prod (Map.proj G i)).trans (h i).down
  · rw [up_sum]
    exact Map.sum _ _ fun i => (h i).up'.trans ((Map.inj G i).prod (Map.inj F i))
  · rw [down_sum]
    exact Map.sum _ _ fun i => ((Map.proj G i).prod (Map.proj F i)).trans (h i).down'

theorem Duality.unit : (empty T ρ hs).Duality (empty T ρ hs) := by
  have he : Rep.down K Unit = shift K (Equiv.punitProd Unit) := by
    ext u ⟨x,y⟩; simp [Rep.down,shift]
  have hu : Rep.up K Unit = shift K (Equiv.punitProd Unit).symm := by
    ext ⟨x,y⟩ u; simp [Rep.up,Rep.down,shift]
  constructor
  · rw [hu]; exact Map.left' _
  · rw [he]; exact Map.left _
  · rw [hu]; exact Map.left' _
  · rw [he]; exact Map.left _

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end

/-! # Bending arbitrary wires, including those underlying contragredient crossings -/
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

open Rep
variable {A B C D} {A' : Grid ρ T hs X} {B' : Grid ρ T hs Y}

theorem Map.column {f : Matrix Y X K} (h : A.Map B f) (ha : A.Duality A') :
    (empty T ρ hs).Map (A'.tensor B) (Rep.column f) := by
  have he : Rep.column f = (1 ⊗ₖ f) * up K X := by
    ext ⟨x,y⟩ u
    simp [Matrix.mul_apply,Fintype.sum_prod_type,up,down,Matrix.one_apply,column_apply,
      ite_mul,mul_ite]
  rw [he]
  exact ha.up'.trans (h.tensorLeft _)

theorem Map.closeL {f : Matrix (X × Z) (X × Y) K}
    (h : (A.tensor B).Map (A.tensor C) f) (ha : A.Duality A') :
    B.Map C (Rep.closeL f) := by
  rw [close_eq]
  exact (ha.up'.expand B).trans ((h.tensorLeft A').trans (ha.down'.compress C))

theorem Map.foldR {f : Matrix Z (Y × X) K} (h : (B.tensor A).Map C f) (ha : A.Duality A') :
    B.Map (C.tensor A') (Matrix.of fun z y => f z.1 (y,z.2)) := by
  have hf := (Map.right' B).trans ((ha.up.tensorLeft B).trans
    ((Map.assoc' B A A').trans (h.tensorRight A')))
  convert hf using 1
  ext ⟨z,x⟩ y
  rw [mul_shift]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,mul_shift,up,down,Matrix.one_apply,
    ite_mul,mul_ite,shift]

theorem Map.unfoldL {f : Matrix (X × Z) Y K} (h : B.Map (A.tensor C) f) (ha : A.Duality A') :
    (A'.tensor B).Map C (Matrix.of fun z u => f (u.1,z) u.2) := by
  have hf := (h.tensorLeft A').trans (ha.down'.compress C)
  convert hf using 1
  ext z ⟨x,y⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,compress_entry,Matrix.one_apply,
    ite_mul,mul_ite]

theorem Map.foldL {f : Matrix Z (X × Y) K} (h : (A.tensor B).Map C f) (ha : A.Duality A') :
    B.Map (A'.tensor C) (Matrix.of fun z y => f z.2 (z.1,y)) := by
  have hf := (ha.up'.expand B).trans (h.tensorLeft A')
  convert hf using 1
  ext ⟨x,z⟩ y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,expand_entry,Matrix.one_apply,
    ite_mul,mul_ite]

theorem Map.unfoldR {f : Matrix (Z × X) Y K} (h : B.Map (C.tensor A) f) (ha : A.Duality A') :
    (B.tensor A').Map C (Matrix.of fun z u => f (z,u.2) u.1) := by
  have hf := ((h.tensorRight A').trans (Map.assoc C A A')).trans
    ((ha.down.tensorLeft C).trans (Map.right C))
  convert hf using 1
  ext z ⟨y,x⟩
  rw [Matrix.mul_assoc,shift_mul,← Matrix.mul_assoc,Matrix.mul_apply]
  simp [mul_shift,Fintype.sum_prod_type,down,Matrix.one_apply,ite_mul,mul_ite]

theorem Map.turnL {f : Matrix (X × Z) (Y × X) K}
    (h : (B.tensor A).Map (A.tensor C) f) (ha : A.Duality A') :
    (A'.tensor B).Map (C.tensor A') (Matrix.of fun w u => f (u.1,w.1) (u.2,w.2)) := by
  have k := (h.foldR ha).trans (Map.assoc A C A')
  have he : (shift K (Equiv.prodAssoc X Z X)) * (Matrix.of fun (z : (X × Z) × X) y => f z.1 (y,z.2))
      = Matrix.of fun (z : X × Z × X) y => f (z.1,z.2.1) (y,z.2.2) := by
    ext i j; rw [shift_mul]; rfl
  rw [he] at k
  exact k.unfoldL ha

theorem Map.turnR {f : Matrix (Z × X) (X × Y) K}
    (h : (A.tensor B).Map (C.tensor A) f) (ha : A.Duality A') :
    (B.tensor A').Map (A'.tensor C) (Matrix.of fun w u => f (w.2,u.2) (w.1,u.1)) := by
  have k := (h.foldL ha).trans (Map.assoc' A' C A)
  have he : (shift K (Equiv.prodAssoc X Z X).symm) * (Matrix.of fun (z : X × Z × X) y => f z.2 (z.1,y))
      = Matrix.of fun (z : (X × Z) × X) y => f (z.1.2,z.2) (z.1.1,y) := by
    ext i j; rw [shift_mul]; rfl
  rw [he] at k
  exact k.unfoldR ha

end Grid
end BraidClosure
end LeanK6.IntegralTensors.RegularMeridian
end
