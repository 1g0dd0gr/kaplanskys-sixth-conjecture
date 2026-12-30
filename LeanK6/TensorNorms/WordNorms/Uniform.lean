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

public import LeanK6.TensorNorms.WordNorms.Coarse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The stable pairing has a cost independent of the words -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker


namespace Central.Ledger
open Wave Powering
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
    (L : Q.Ledger γ)
    {U V W Z : Letter.{0} t (read b)}

    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}

theorem initial (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R) :
    Fee (7*L.C) (Q.under γ u v f) ((words Q γ u v).pure f 1) := by
  have h := ((Fee.refl (Q.price γ u v f.val)).add (L.structural (hQ.ident .unit))).trans
    (L.tensor u v .unit .unit f.val (1 : Matrix Unit Unit (Local p)))
  rw [add_zero] at h
  exact h.widen (by linarith only)

theorem initial_dual (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (e : arrows V.R U.R ≃ₗ[Local p] Dual (Local p) (arrows U.R V.R))
    (he : ∀ f g, e f g = Matrix.trace (f.val*g.val)) (f : arrows V.R U.R) :
    Fee (15*L.C) (dual (ν p) (fun x => (words Q γ u v).pure x 1) (e f))
      ((words Q γ v u).pure f 1) := by
  have ht : Fee (7*L.C) (dual (ν p) (fun x => (words Q γ u v).pure x 1) (e f))
      (dual (ν p) (Q.under γ u v) (e f)) :=
    dual_compare _ _ (Q.under_norm γ u v) (L.coarse hQ u v).first_norm
      (local_balls p) (ν_surjective p) (7*L.C) (fun x => L.initial hQ u v x) (e f)
  have hz : Fee L.C (dual (ν p) (Q.under γ u v) (e f)) (Q.under γ v u f) :=
    L.dual_upper v u e he f
  exact ((ht.trans hz).trans (L.initial hQ v u f)).widen (by linarith only)

theorem all_dual (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (e : arrows V.R U.R ≃ₗ[Local p] Dual (Local p) (arrows U.R V.R))
    (he : ∀ f g, e f g = Matrix.trace (f.val*g.val)) :
    PairingGap (ν p) ((words Q γ u v).stable (42*L.C)) ((words Q γ v u).stable (42*L.C))
      e ((42*L.C+15*L.C+42*L.C : ℝ) : WithTop ℝ) := by
  apply (L.coarse hQ u v).stable_pairing (L.coarse hQ v u)
    (local_balls p) (ν_surjective p) e (D := 0) (E := 15*L.C)
  · intro x y k
    rw [WithTop.coe_zero,zero_add,he,← tower_trace (b := b) (hb := hb) x y k]
    exact (Q.price_comp γ (label u k) (label v k) (label u k)
      (tower b hb V U k (fun _ => y)) (tower b hb U V k (fun _ => x))).trans
      (Q.price_trace γ (label u k) _)
  · exact fun f => L.initial_dual hQ u v e he f

end Central.Ledger
end LeanK6.Power.Half.Double
