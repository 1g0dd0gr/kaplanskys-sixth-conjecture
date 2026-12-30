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

public import LeanK6.Divisibility.ProductActions.RDPad
public import LeanK6.Divisibility.ProductActions.RDFeed
public import LeanK6.TensorNorms.Filtrations.Partial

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

/-- The positive tensor powers, with `grow Y n` representing `n + 1` factors. -/
def grow (Y : Tag b hb) : ℕ → Tag b hb
  | 0 => Y
  | n+1 => (grow Y n).prod Y

variable {be hbe}

def sail : ∀ n : ℕ, (X.V × (seq X W n).V) ≃
    (((grow Y n).V × (grow Y n).V) × W.V)
  | 0 => P.prodCongr (Equiv.refl _)
  | n+1 => (P.prodCongr (sail n)).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((Tile.pack Y.V (grow Y n).V).prodCongr (Equiv.refl W.V)))

/-- Nested evaluation on `B`.  The second tensor factor has reversed order,
so `X_Y X_Z` is identified with `X_(Z ⊗ Y)`.  Both pairs of coordinates
are reversed by `Tile.pack`. -/
theorem multiply (Z : Tag b hb) (i : Y.V × Y.V) (j : Z.V × Z.V) :
    orbit (read b) Y.act i * orbit (read b) Z.act j =
      orbit (read b) (Z.prod Y).act (Tile.pack Y.V Z.V (i,j)) := by
  unfold orbit
  rw [LeanK6.LocalBridge.coefficient_product (read_valid b hb)]
  congr 1
  funext h
  change _ = (Z.act.tensor (read_valid b hb) Y.act).mat h (j.1,i.1) (j.2,i.2)
  simp only [Action.tensor,combine_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.kronecker_apply,smul_eq_mul,mul_assoc]

theorem op_lift {B D A : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (F : A → Matrix B B K) (q : Matrix B D K) (i : B) (z : A × D) :
    (LeanK6.Flag.TensorSlots.State.op F * lift A q) i z = (F z.1 * q) i z.2 := by
  simp [LeanK6.Flag.TensorSlots.State.op,lift,Matrix.mul_apply,Matrix.one_apply,
    Fintype.sum_prod_type]

def packet (Y : Tag b hb) {D : Type} (q : Matrix ι D K) :=
  LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act) * lift (Y.V × Y.V) q

theorem front_grow (q : Matrix ι W.V K) (n : ℕ) :
    front X W (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P)) q n =
      packet (grow Y n) q * perm K (sail X W Y P n) := by
  induction n with
  | zero =>
    ext i z
    rw [mul_perm_entry]
    unfold packet front
    rw [op_lift,op_lift]
    rfl
  | succ n ih =>
    ext i z
    change (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P) *
      lift X.V (front X W (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y.act ∘ P)) q n)) i z = _
    rw [ih,op_lift,← Matrix.mul_assoc,mul_perm_entry,mul_perm_entry]
    change (orbit (read b) Y.act (P z.1) * packet (grow Y n) q) i
      (sail X W Y P n z.2) = _
    unfold packet
    rw [Matrix.mul_apply]
    simp_rw [op_lift]
    rw [← Matrix.mul_apply,← Matrix.mul_assoc,multiply]
    rfl


end LeanK6.TraceBounds.Stage
