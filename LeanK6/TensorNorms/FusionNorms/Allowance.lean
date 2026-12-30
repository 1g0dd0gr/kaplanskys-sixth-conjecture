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

public import LeanK6.TensorNorms.WordNorms.Allowance
public import LeanK6.TensorNorms.FusionNorms.Ledger

@[expose] public section

/-!
# Central maps and the two directions of the pairing comparison in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central.Ledger
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    (L : Q.Ledger)
    {U V W Z : Letter.{0} t (read b)}


theorem row (u : Form b hb Λ U) (i : Q.Cell u) :
    ((-L.C : ℝ) : WithTop ℝ) ≤ Q.r u (.atom i.1) ⟨_,Q.row_mem u i⟩ := by
  have hh := ((LeanK6.Flag.nat_nonneg (ν p) _).trans (Q.row_value u i)).trans
    (add_le_add_left L.rows _)
  have h := add_le_add_right hh ((-L.C : ℝ) : WithTop ℝ)
  rwa [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h

theorem central (u : Form b hb Λ U) (v : Form b hb Λ V) (f : 𝓚.hom u v) :
    ((-(2*L.C) : ℝ) : WithTop ℝ) + Q.r u v f ≤ Q.price u v f.val := by
  apply (Q.price_le u v _ _).mpr
  intro i j
  let g : 𝓚.hom (.atom j.1) (.atom i.1) :=
    ⟨Q.part u v f.val i j,𝓚.comp (𝓚.comp (Q.row_mem v i) f.property) (Q.col_mem u j)⟩
  apply (L.tiny (.inl j.1) (.inl i.1) g).mono
  have h := Q.comp (.atom j.1) u (.atom i.1)
    ⟨_,𝓚.comp (Q.row_mem v i) f.property⟩ ⟨_,Q.col_mem u j⟩
  rw [Q.col_value,add_zero] at h
  rw [show -(2*L.C) = -L.C + -L.C by ring,WithTop.coe_add,add_assoc]
  exact add_le_add_right (((add_le_add_left (L.row v i) _).trans
    (Q.comp u v _ ⟨_,Q.row_mem v i⟩ f)).trans h) _

abbrev pci (Q : Central 𝓚 N)
    (u : Form b hb Λ U) (v : Form b hb Λ V) (k : Q.Cell (u.tensor v)) :
    Matrix (U.V × V.V) ((Λ k.1).V) (Local p) := Q.ci (u.tensor v) k

abbrev ppr (Q : Central 𝓚 N)
    (u : Form b hb Λ U) (v : Form b hb Λ V) (k : Q.Cell (u.tensor v)) :
    Matrix ((Λ k.1).V) (U.V × V.V) (Local p) := Q.pr (u.tensor v) k

theorem from_pair (u : Form b hb Λ U) (v : Form b hb Λ V)
    (i : Q.Cell u) (j : Q.Cell v) (k : Q.Cell (u.tensor v)) :
    Bound (((-(2*L.C) : ℝ) : WithTop ℝ))
      (ppr Q u v k * (Q.ci u i ⊗ₖ Q.ci v j)) := by
  let g : 𝓚.hom (shape (.inr (i.1,j.1))) (.atom k.1) :=
    ⟨_,𝓚.comp (Q.row_mem (u.tensor v) k)
      (𝓚.tensor (Q.col_mem u i) (Q.col_mem v j))⟩
  have ht := Q.tensor (.atom i.1) u (.atom j.1) v
    ⟨_,Q.col_mem u i⟩ ⟨_,Q.col_mem v j⟩
  rw [Q.col_value,Q.col_value,zero_add] at ht
  apply (L.tiny (.inr (i.1,j.1)) (.inl k.1) g).mono
  rw [show -(2*L.C) = -L.C + -L.C by ring,WithTop.coe_add]
  apply add_le_add_right
  exact (le_of_eq (add_zero _).symm).trans ((add_le_add (L.row _ k) ht).trans
    (Q.comp (.tensor (.atom i.1) (.atom j.1)) (u.tensor v)
      (.atom k.1) ⟨_,Q.row_mem (u.tensor v) k⟩
      ⟨_,𝓚.tensor (Q.col_mem u i) (Q.col_mem v j)⟩))

theorem to_pair (u : Form b hb Λ U) (v : Form b hb Λ V)
    (i : Q.Cell u) (j : Q.Cell v) (k : Q.Cell (u.tensor v)) :
    Bound (((-(3*L.C) : ℝ) : WithTop ℝ))
      ((Q.pr u i ⊗ₖ Q.pr v j) * pci Q u v k) := by
  let g : 𝓚.hom (.atom k.1) (shape (.inr (i.1,j.1))) :=
    ⟨_,𝓚.comp (𝓚.tensor (Q.row_mem u i) (Q.row_mem v j))
      (Q.col_mem (u.tensor v) k)⟩
  have ht := Q.tensor u (.atom i.1) v (.atom j.1)
    ⟨_,Q.row_mem u i⟩ ⟨_,Q.row_mem v j⟩
  apply (L.tiny (.inl k.1) (.inr (i.1,j.1)) g).mono
  have hm := Q.comp (.atom k.1) (u.tensor v)
    (.tensor (.atom i.1) (.atom j.1))
    ⟨_,𝓚.tensor (Q.row_mem u i) (Q.row_mem v j)⟩
    ⟨_,Q.col_mem (u.tensor v) k⟩
  rw [Q.col_value,add_zero] at hm
  rw [show -(3*L.C) = -L.C + (-L.C + -L.C) by ring,WithTop.coe_add,WithTop.coe_add]
  exact add_le_add_right (((add_le_add (L.row u i) (L.row v j)).trans ht).trans hm) _

end Central.Ledger
end LeanK6.Power.Half.Double.Fus
