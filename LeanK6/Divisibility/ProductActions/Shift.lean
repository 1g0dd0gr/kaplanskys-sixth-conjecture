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

public import LeanK6.TensorNorms.Filtrations.Closure
public import LeanK6.Divisibility.TensorProducts.Index

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Matrix
open scoped TensorProduct Kronecker Matrix
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField LeanK6.Orthogonal LeanK6.PartialTrace
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 68000
set_option maxRecDepth 6000
variable {p : ℕ} [Fact p.Prime] {ι κ H : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι (Local p) H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')
    {U V W Z X P : Letter.{0} t (read b)}
local notation "K" => Local p
local notation "ju" => letter hb e hb'
local notation "M₁" => Forgotten (b.reindex e) hb'

def gap {A B : Type} [Fintype A] [Fintype B]
    (P : Submodule K (Matrix B A K)) (Q : Submodule K (Matrix A B K))
    (s : P → Value) (r : Q → Value) (C : ℝ) : Prop :=
  ∀ (F : Q ≃ₗ[K] Dual K P),
  (∀ f g, F f g = Matrix.trace (f.val * g.val)) → PairingGap (ν p) s r F C

theorem gap_shift {A B : Type} [Fintype A] [Fintype B]
    {P P' : Submodule K (Matrix B A K)} {Q Q' : Submodule K (Matrix A B K)}
    (h : P = P') (k : Q = Q') {s : P' → Value} {r : Q' → Value} {C : ℝ}
    (g : gap P' Q' s r C) :
    gap P Q (s ∘ LinearEquiv.ofEq _ _ h) (r ∘ LinearEquiv.ofEq _ _ k) C := by
  cases h; cases k; exact g

omit [DecidableEq ι] [DecidableEq κ] in
theorem arrows_eq (U V : Letter.{0} t (read b)) :
    arrows U.R V.R = arrows (ju U).R (ju V).R := by
  ext f
  constructor
  · intro h j; exact h (e.symm j)
  · intro h i
    simpa only [mat_R,e.symm_apply_apply] using h (e i)

def arrowShift (U V : Letter.{0} t (read b)) :
    arrows U.R V.R ≃ₗ[K] arrows (ju U).R (ju V).R :=
  LinearEquiv.ofEq _ _ (arrows_eq hb e hb' U V)

theorem rate_heq (M : Forgotten b hb) {u : Form b hb U} {v : Form b hb V}
    {w : Form b hb W} {z : Form b hb Z}
    (hu : U = W) (hv : V = Z) (a : HEq u w) (c : HEq v z)
    {f : Matrix V.V U.V K} {g : Matrix Z.V W.V K} (h : HEq f g) :
    M.rate u v f = M.rate w z g := by
  cases hu; cases hv; cases a; cases c; cases h; rfl

theorem cost_heq (M : Forgotten b hb) {u : Form b hb U} {v : Form b hb V}
    {w : Form b hb W} {z : Form b hb Z}
    (hu : U = W) (hv : V = Z) (a : HEq u w) (c : HEq v z)
    {f : Matrix V.V U.V K} {g : Matrix Z.V W.V K} (h : HEq f g) {r : Value} :
    M.Cost u v f r ↔ M.Cost w z g r := by
  cases hu; cases hv; cases a; cases c; cases h; rfl

end LeanK6.Power.Half.Double.Index
