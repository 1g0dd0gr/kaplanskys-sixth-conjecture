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

public import LeanK6.InvariantTensors.TensorLattice.Words.Constants
public import LeanK6.TensorNorms.SimpleObjects.Bends
public import LeanK6.TensorNorms.Filtrations.Natural
public import LeanK6.TensorNorms.Filtrations.Read

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

section
variable {A B C D E F K : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] (a : Matrix D A K) (c : Matrix E B K)
  (f : Matrix F C K)

theorem perm_assoc :
    perm K (Equiv.prodAssoc D E F) * ((a ⊗ₖ c) ⊗ₖ f) =
      (a ⊗ₖ (c ⊗ₖ f)) * perm K (Equiv.prodAssoc A B C) := by
  ext ⟨d,e,l⟩ ⟨⟨i,j⟩,r⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact mul_assoc _ _ _

theorem perm_assoc_inv :
    perm K (Equiv.prodAssoc D E F).symm * (a ⊗ₖ (c ⊗ₖ f)) =
      ((a ⊗ₖ c) ⊗ₖ f) * perm K (Equiv.prodAssoc A B C).symm := by
  ext ⟨⟨d,e⟩,l⟩ ⟨i,j,r⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact (mul_assoc _ _ _).symm

theorem perm_left :
    perm K (Equiv.punitProd D) * ((1 : Matrix Unit Unit K) ⊗ₖ a) =
      a * perm K (Equiv.punitProd A) := by
  ext i ⟨⟨⟩,j⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact one_mul _

theorem perm_left_inv :
    perm K (Equiv.punitProd D).symm * a =
      ((1 : Matrix Unit Unit K) ⊗ₖ a) * perm K (Equiv.punitProd A).symm := by
  ext ⟨⟨⟩,i⟩ j
  rw [Simple.perm_mul,Simple.mul_perm]
  exact (one_mul _).symm

theorem perm_right :
    perm K (Equiv.prodPUnit D) * (a ⊗ₖ (1 : Matrix Unit Unit K)) =
      a * perm K (Equiv.prodPUnit A) := by
  ext i ⟨j,⟨⟩⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact mul_one _

theorem perm_right_inv :
    perm K (Equiv.prodPUnit D).symm * a =
      (a ⊗ₖ (1 : Matrix Unit Unit K)) * perm K (Equiv.prodPUnit A).symm := by
  ext ⟨i,⟨⟩⟩ j
  rw [Simple.perm_mul,Simple.mul_perm]
  exact (mul_one _).symm

theorem perm_reverse :
    perm K (Equiv.prodComm D E) * (aᵀ ⊗ₖ cᵀ)ᵀ =
      (c ⊗ₖ a) * perm K (Equiv.prodComm A B) := by
  ext ⟨d,e⟩ ⟨i,j⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact mul_comm _ _

theorem perm_reverse_inv :
    perm K (Equiv.prodComm D E).symm * (c ⊗ₖ a) =
      (aᵀ ⊗ₖ cᵀ)ᵀ * perm K (Equiv.prodComm A B).symm := by
  ext ⟨d,e⟩ ⟨i,j⟩
  rw [Simple.perm_mul,Simple.mul_perm]
  exact mul_comm _ _

end

theorem assoc (u v w : W S) : Supports T N ((u.tensor v).tensor w) (u.tensor (v.tensor w))
    (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V)) := by
  apply by_columns T N ((u.tensor v).tensor w) (u.tensor (v.tensor w)) (.assoc (T.frame u) (T.frame v) (T.frame w))
  rintro ⟨⟨i,j⟩,l⟩
  exact ⟨(i,j,l),_,.assoc (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j))
    (T.frame ((blocks T w).word l)),
    perm_assoc ((blocks T u).inc i) ((blocks T v).inc j) ((blocks T w).inc l)⟩

theorem assocInv (u v w : W S) : Supports T N (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
    (perm k (Equiv.prodAssoc (T.X u).V (T.X v).V (T.X w).V).symm) := by
  apply by_columns T N (u.tensor (v.tensor w)) ((u.tensor v).tensor w) (.assocInv (T.frame u) (T.frame v) (T.frame w))
  rintro ⟨i,j,l⟩
  exact ⟨((i,j),l),_,.assocInv (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j))
    (T.frame ((blocks T w).word l)),
    perm_assoc_inv ((blocks T u).inc i) ((blocks T v).inc j) ((blocks T w).inc l)⟩

theorem lunit (u : W S) : Supports T N (.tensor .unit u) u
    (perm k (Equiv.punitProd (T.X u).V)) := by
  apply by_columns T N (.tensor .unit u) u (.lunit (T.frame u))
  rintro ⟨_,i⟩
  exact ⟨i,_,.lunit (T.frame ((blocks T u).word i)),perm_left ((blocks T u).inc i)⟩

theorem lunitInv (u : W S) : Supports T N u (.tensor .unit u)
    (perm k (Equiv.punitProd (T.X u).V).symm) := by
  apply by_columns T N u (.tensor .unit u) (.lunitInv (T.frame u))
  intro i
  exact ⟨((),i),_,.lunitInv (T.frame ((blocks T u).word i)),perm_left_inv ((blocks T u).inc i)⟩

theorem runit (u : W S) : Supports T N (u.tensor .unit) u
    (perm k (Equiv.prodPUnit (T.X u).V)) := by
  apply by_columns T N (u.tensor .unit) u (.runit (T.frame u))
  rintro ⟨i,_⟩
  exact ⟨i,_,.runit (T.frame ((blocks T u).word i)),perm_right ((blocks T u).inc i)⟩

theorem runitInv (u : W S) : Supports T N u (u.tensor .unit)
    (perm k (Equiv.prodPUnit (T.X u).V).symm) := by
  apply by_columns T N u (u.tensor .unit) (.runitInv (T.frame u))
  intro i
  exact ⟨(i,()),_,.runitInv (T.frame ((blocks T u).word i)),perm_right_inv ((blocks T u).inc i)⟩

theorem reverse (u v : W S) : Supports T N (u.tensor v).dual (v.dual.tensor u.dual)
    (perm k (Equiv.prodComm (T.X u).V (T.X v).V)) := by
  apply by_columns T N (u.tensor v).dual (v.dual.tensor u.dual) (.reverse (T.frame u) (T.frame v))
  rintro ⟨i,j⟩
  exact ⟨(j,i),_,.reverse (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j)),
    perm_reverse ((blocks T u).proj i)ᵀ ((blocks T v).proj j)ᵀ⟩

theorem reverseInv (u v : W S) : Supports T N (v.dual.tensor u.dual) (u.tensor v).dual
    (perm k (Equiv.prodComm (T.X u).V (T.X v).V).symm) := by
  apply by_columns T N (v.dual.tensor u.dual) (u.tensor v).dual (.reverseInv (T.frame u) (T.frame v))
  rintro ⟨j,i⟩
  exact ⟨(i,j),_,.reverseInv (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j)),
    perm_reverse_inv ((blocks T u).proj i)ᵀ ((blocks T v).proj j)ᵀ⟩

theorem braid (u v : W S) : Supports T N (u.tensor v) (v.tensor u)
    (cross (T.X u).A (T.X v).R) := by
  apply by_columns T N (u.tensor v) (v.tensor u) (.braid (T.frame u) (T.frame v))
  rintro ⟨i,j⟩
  exact ⟨(j,i),_,.braid (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j)),
    (natural_two (A := (T.X ((blocks T u).word i)).A) (A' := (T.X u).A)
      (R := (T.X ((blocks T v).word j)).R) (R' := (T.X v).R) _ _
      ((blocks T u).hi i).2 ((blocks T v).hi j).1).symm⟩

theorem unbraid (u v : W S) : Supports T N (v.tensor u) (u.tensor v)
    (inverseCross (T.X u).A (T.X v).R (antipode (read b))) := by
  apply by_columns T N (v.tensor u) (u.tensor v) (.unbraid (T.frame u) (T.frame v))
  rintro ⟨j,i⟩
  exact ⟨(i,j),_,.unbraid (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j)),
    (inverse_natural (A := (T.X ((blocks T u).word i)).A) (A' := (T.X u).A)
      (R := (T.X ((blocks T v).word j)).R) (R' := (T.X v).R) (read_reverse b hb hs) _ _
      ((blocks T u).hi i).2 ((blocks T v).hi j).1).symm⟩

end LeanK6.Divisibility.SimpleWords
