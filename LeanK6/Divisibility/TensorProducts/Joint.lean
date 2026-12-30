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

public import LeanK6.Divisibility.TensorProducts.Columns
public import LeanK6.Divisibility.TensorProducts.CoverSum
public import LeanK6.Divisibility.TensorProducts.CoverDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The external central norm, assembled from covers. -/
noncomputable section
namespace LeanK6.TraceBounds.External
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


variable {N : ℕ} (Q : Central b hb N)
  {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)
  {r : ℕ} {m : Fin r → ℕ} {w : Slot (BlockIx m) → Local p}
  {GE : Generators (times t t) (read be) (matrixTable m)}
  (Γ : Block.Realizes.{0} GE w)
  (A : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)

/-- The external product remembers both word presentations. -/
def Tile.display (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (he : read be = grid (read b) (cop (read b))) (X : Tile b hb) :
    Form be hbe (X.out hs he) :=
  .box _ X.l.spelling X.r.spelling

theorem Tile.eq_of_spelling {X Y : Tile b hb} (hl : X.l.spelling = Y.l.spelling)
    (hr : X.r.spelling = Y.r.spelling) : X = Y := by
  rcases X with ⟨L,R,l,r⟩
  rcases Y with ⟨L',R',l',r'⟩
  obtain ⟨rfl,e⟩ := Form.spelling_injective l l' hl
  obtain ⟨rfl,f⟩ := Form.spelling_injective r r' hr
  rw [eq_of_heq e,eq_of_heq f]

namespace Cover
variable {U V W Z : Letter.{0} (times t t) (read be)}

/-- Read the indicated external product when the label describes a tile
over this table. Other letters retain their chosen decomposition. -/
def displayed (U : Letter.{0} (times t t) (read be)) (l r : Spelling (Local p)) :
    Cover hb hs he U := by
  classical
  exact if h : ∃ C : Cover hb hs he U, ∃ X : Tile b hb,
      X.l.spelling = l ∧ X.r.spelling = r ∧ HEq C (singleton hs he X)
    then h.choose else A U

def assign {U : Letter.{0} (times t t) (read be)} (u : Form be hbe U) : Cover hb hs he U :=
  match u with
  | .atom W => A W
  | .box W l r => displayed be A W l r
  | .unit => star be hbe hb hs he
  | .tensor u v => (assign u).tensor be hbe (assign v)
  | .dual hse u => (assign u).dual hs hbe hse
  | .sum u => sum fun i => assign (u i)

theorem assign_display (X : Tile b hb) :
    assign be hbe A (Tile.display be hbe hs he X) = singleton hs he X := by
  classical
  have h : ∃ C : Cover hb hs he (X.out hs he), ∃ Y : Tile b hb,
      Y.l.spelling = X.l.spelling ∧ Y.r.spelling = X.r.spelling ∧
      HEq C (singleton hs he Y) := ⟨_,X,rfl,rfl,HEq.rfl⟩
  change displayed be A (X.out hs he) X.l.spelling X.r.spelling = _
  rw [displayed,dite_eq_left h]
  obtain ⟨Y,hl,hr,hC⟩ := h.choose_spec
  obtain rfl := Tile.eq_of_spelling hl hr
  exact eq_of_heq hC

def joint (tw : Tile.TensorRule t (read b) := Tile.tensor_of_turn t (read b)) : Central be hbe (N*N) where
  hN := Nat.mul_ne_zero Q.hN Q.hN
  r u v := (assign be hbe A u).cost Q (assign be hbe A v)
  norm u v := (assign be hbe A u).cost_norm Q (assign be hbe A v)
  gap u v e hex := (assign be hbe A u).cost_gap Q γ (assign be hbe A v) Γ e hex
  comp u v w g f := (assign be hbe A u).cost_comp Q (assign be hbe A v) (assign be hbe A w) f g
  tensor u v w z f g :=
    (assign be hbe A u).cost_tensor be hbe (assign be hbe A w) (assign be hbe A v)
      (assign be hbe A z) Q f g tw

theorem support (u : Form be hbe U) (v : Form be hbe V) (F : Matrix V.V U.V (Local p)) :
    (joint be hbe Q γ Γ A).Support u v F ↔ (assign be hbe A u).Allows Q (assign be hbe A v) 0 F :=
  ((assign be hbe A u).allows_iff Q (assign be hbe A v) 0 F).symm


end Cover
end LeanK6.TraceBounds.External
