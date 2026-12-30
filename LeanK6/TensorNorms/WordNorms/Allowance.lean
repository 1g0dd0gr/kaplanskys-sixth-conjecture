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

public import LeanK6.TensorNorms.WordNorms.Ledger

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Uniform bounds for central blocks and for changing product decompositions -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central.Ledger
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
    (L : Q.Ledger γ)
    {U V W Z : Letter.{0} t (read b)}


theorem row (u : Form b hb U) (i : Q.Cell γ u) :
    ((-L.C : ℝ) : WithTop ℝ) ≤ Q.r u (.atom (γ.simpF i.1)) ⟨_,Q.row_mem γ u i⟩ := by
  have hh := ((LeanK6.Flag.nat_nonneg (ν p) _).trans (Q.row_value γ u i)).trans
    (add_le_add_left L.rows _)
  have h := add_le_add_right hh ((-L.C : ℝ) : WithTop ℝ)
  rwa [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h

theorem central (u : Form b hb U) (v : Form b hb V) (f : Maps U V) :
    ((-(2*L.C) : ℝ) : WithTop ℝ) + Q.r u v f ≤ Q.price γ u v f.val := by
  apply (Q.price_le γ u v _ _).mpr
  intro i j
  let g : Maps (γ.simpF j.1) (γ.simpF i.1) :=
    ⟨Q.part γ u v f.val i j,Maps.comp (Maps.comp (Q.row_mem γ v i) f.property) (Q.col_mem γ u j)⟩
  apply (L.tiny (.inl j.1) (.inl i.1) g).mono
  have h := Q.comp (.atom (γ.simpF j.1)) u (.atom (γ.simpF i.1))
    ⟨_,Maps.comp (Q.row_mem γ v i) f.property⟩ ⟨_,Q.col_mem γ u j⟩
  rw [Q.col_value,add_zero] at h
  rw [show -(2*L.C) = -L.C + -L.C by ring,WithTop.coe_add,add_assoc]
  exact add_le_add_right (((add_le_add_left (L.row v i) _).trans
    (Q.comp u v _ ⟨_,Q.row_mem γ v i⟩ f)).trans h) _

abbrev pci (Q : Central b hb N) (γ : Block.Realizes.{0} G z)
    (u : Form b hb U) (v : Form b hb V) (k : Q.Cell γ (u.tensor v)) :
    Matrix (U.V × V.V) (Fin (d k.1)) (Local p) := Q.ci γ (u.tensor v) k

abbrev ppr (Q : Central b hb N) (γ : Block.Realizes.{0} G z)
    (u : Form b hb U) (v : Form b hb V) (k : Q.Cell γ (u.tensor v)) :
    Matrix (Fin (d k.1)) (U.V × V.V) (Local p) := Q.pr γ (u.tensor v) k

theorem from_pair (u : Form b hb U) (v : Form b hb V)
    (i : Q.Cell γ u) (j : Q.Cell γ v) (k : Q.Cell γ (u.tensor v)) :
    Bound (((-(2*L.C) : ℝ) : WithTop ℝ))
      (ppr Q γ u v k * (Q.ci γ u i ⊗ₖ Q.ci γ v j)) := by
  let g : Maps (small (hb := hb) γ (.inr (i.1,j.1))) (γ.simpF k.1) :=
    ⟨_,Maps.comp (Q.row_mem γ (u.tensor v) k)
      (Maps.tensor b hb (Q.col_mem γ u i) (Q.col_mem γ v j))⟩
  have ht := Q.tensor (.atom (γ.simpF i.1)) u (.atom (γ.simpF j.1)) v
    ⟨_,Q.col_mem γ u i⟩ ⟨_,Q.col_mem γ v j⟩
  rw [Q.col_value,Q.col_value,zero_add] at ht
  apply (L.tiny (.inr (i.1,j.1)) (.inl k.1) g).mono
  rw [show -(2*L.C) = -L.C + -L.C by ring,WithTop.coe_add]
  apply add_le_add_right
  exact (le_of_eq (add_zero _).symm).trans ((add_le_add (L.row _ k) ht).trans
    (Q.comp (.tensor (.atom (γ.simpF i.1)) (.atom (γ.simpF j.1))) (u.tensor v)
      (.atom (γ.simpF k.1)) ⟨_,Q.row_mem γ (u.tensor v) k⟩
      ⟨_,Maps.tensor b hb (Q.col_mem γ u i) (Q.col_mem γ v j)⟩))

theorem to_pair (u : Form b hb U) (v : Form b hb V)
    (i : Q.Cell γ u) (j : Q.Cell γ v) (k : Q.Cell γ (u.tensor v)) :
    Bound (((-(3*L.C) : ℝ) : WithTop ℝ))
      ((Q.pr γ u i ⊗ₖ Q.pr γ v j) * pci Q γ u v k) := by
  let g : Maps (γ.simpF k.1) (small (hb := hb) γ (.inr (i.1,j.1))) :=
    ⟨_,Maps.comp (Maps.tensor b hb (Q.row_mem γ u i) (Q.row_mem γ v j))
      (Q.col_mem γ (u.tensor v) k)⟩
  have ht := Q.tensor u (.atom (γ.simpF i.1)) v (.atom (γ.simpF j.1))
    ⟨_,Q.row_mem γ u i⟩ ⟨_,Q.row_mem γ v j⟩
  apply (L.tiny (.inl k.1) (.inr (i.1,j.1)) g).mono
  have hm := Q.comp (.atom (γ.simpF k.1)) (u.tensor v)
    (.tensor (.atom (γ.simpF i.1)) (.atom (γ.simpF j.1)))
    ⟨_,Maps.tensor b hb (Q.row_mem γ u i) (Q.row_mem γ v j)⟩
    ⟨_,Q.col_mem γ (u.tensor v) k⟩
  rw [Q.col_value,add_zero] at hm
  rw [show -(3*L.C) = -L.C + (-L.C + -L.C) by ring,WithTop.coe_add,WithTop.coe_add]
  exact add_le_add_right (((add_le_add (L.row u i) (L.row v j)).trans ht).trans hm) _

end Central.Ledger
end LeanK6.Power.Half.Double
