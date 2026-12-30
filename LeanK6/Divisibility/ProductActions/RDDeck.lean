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

public import LeanK6.TensorNorms.WordNorms.Reverse
public import LeanK6.Divisibility.TensorProducts.Line
public import LeanK6.Divisibility.ProductActions.RDTower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}




open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.PartialTrace
local notation "K" => Local p
variable (X W : Tag be hbe) (Y : Tag b hb) (P : X.V ≃ Y.V × Y.V)

variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
    (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)
    {U V Z D : Letter.{0} (times t t) (read be)}
    {S : Cover hb hs he U} {T : Cover hb hs he V}
    {L : Cover hb hs he Z} {J : Cover hb hs he D}

theorem combinePerm {e : U.V ≃ V.V} {f : V.V ≃ Z.V}
    (u : S.Allows Q T 0 (perm K e)) (v : T.Allows Q L 0 (perm K f)) :
    S.Allows Q L 0 (perm K (e.trans f)) := by
  have h : perm K (e.trans f) = perm K f * perm K e := by
    ext i j
    rw [mul_perm_entry]
    rfl
  rw [h]
  exact Cover.Allows.link be v u

theorem couplePerm {e : U.V ≃ V.V} {f : Z.V ≃ D.V}
    (u : S.Allows Q T 0 (perm K e)) (v : L.Allows Q J 0 (perm K f)) :
    (S.tensor be hbe L).Allows Q (T.tensor be hbe J) 0 (perm K (e.prodCongr f)) := by
  rw [← Cover.paired_perm]
  exact Cover.Allows.join be hbe u v

include R in
theorem sail_free (hP : (Cover.assign be hbe A X.form).Allows Q
    (Tile.flat be hs he Y.form) 0 (perm K P)) (n : ℕ) :
    (Cover.assign be hbe A (X.prod (seq X W n)).form).Allows Q
      ((Tile.flat be hs he (grow Y n).form).tensor be hbe (Cover.assign be hbe A W.form))
        0 (perm K (sail X W Y P n)) := by
  let T := Cover.assign be hbe A W.form
  have hW : T.Allows Q T 0 (perm K (Equiv.refl W.V)) := by
    rw [show perm K (Equiv.refl W.V) = 1 by ext; simp [perm,Matrix.one_apply]]
    exact T.identity be R
  induction n with
  | zero => exact couplePerm be hbe hP hW
  | succ n ih =>
    have a := couplePerm be hbe hP ih
    have c := (Cover.associator be hbe (Tile.flat be hs he Y.form)
      (Tile.flat be hs he (grow Y n).form) T R).2
    have d := couplePerm be hbe (Tile.merge_val be hbe Y.form (grow Y n).form hs he R) hW
    have k := combinePerm be c d
    have r := combinePerm be a k
    exact r


end LeanK6.TraceBounds.Stage

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}




open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.PartialTrace
local notation "K" => Local p

open LeanK6.TraceBounds.Center
open scoped Matrix
variable {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)
  (Y : Tag b hb)

include R in
theorem fold_col {U V : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V}
    {F : Matrix V.V U.V K} (hF : Q.Support u v F) :
    Q.Support (v.dual hs) (u.dual hs) Fᵀ := by
  have h := (R.runit (u.dual hs)).1.comp
    (((R.ident (u.dual hs)).tensor ((R.cap v).comp (hF.tensor (R.ident (v.dual hs))))).comp
      ((R.assoc (u.dual hs) u (v.dual hs)).1.comp
        (((R.cup u).tensor (R.ident (v.dual hs))).comp (R.lunit (v.dual hs)).2)))
  rw [← Loom.bend F]
  exact h

def basic (i : Fin n) : Tag b hb := ⟨_, .atom (γ.simpF i)⟩

/-- A term `F(b)* ⊠ F(p_b)` from the composition-dual column and row bases. -/
def splitter (Q : Central b hb N) (a : Q.Cell γ Y.form) :
    Matrix ((basic (hb:=hb) γ a.1).V × (basic (hb:=hb) γ a.1).V) (Y.V × Y.V) K :=
  (Center.col (γ.actF Y.obj) (Q.cuts γ Y.form) a)ᵀ ⊗ₖ
   Center.row (γ.actF Y.obj) (Q.cuts γ Y.form) a

include R in
theorem split_price (c : ℝ) (hc : ν p ((N:K)^2) ≤ c) (a : Q.Cell γ Y.form) :
    (Tile.flat be hs he Y.form).Allows Q
      (Tile.flat be hs he (basic (hb:=hb) γ a.1).form) ↑(-c) (splitter γ Y Q a) := by
  have hh := ((LeanK6.Flag.nat_nonneg (ν p) _).trans (Q.row_value γ Y.form a)).trans
    (add_le_add_left hc _)
  have k := add_le_add_right hh ((-c : ℝ) : WithTop ℝ)
  rw [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at k
  have cp : Q.Support (.atom (γ.simpF a.1)) Y.form
      (Center.col (γ.actF Y.obj) (Q.cuts γ Y.form) a) :=
    ⟨Q.col_mem γ Y.form a,(Q.col_value γ Y.form a).ge⟩
  obtain ⟨h,h'⟩ := fold_col R cp
  refine Cover.Allows.tiled be (Tile.pad hs Y.form) (Tile.pad hs (basic (hb:=hb) γ a.1).form) (splitter γ Y Q a) ?_
  refine Admits.basis (Q:=Q) (X:=Tile.pad hs Y.form) (Y:=Tile.pad hs (basic (hb:=hb) γ a.1).form) ⟨_,h⟩ ⟨_,Q.row_mem γ Y.form a⟩ ?_
  exact le_trans k (le_add_of_nonneg_left h')


end LeanK6.TraceBounds.Stage
