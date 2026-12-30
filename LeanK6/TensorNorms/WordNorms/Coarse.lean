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

public import LeanK6.TensorNorms.WordNorms.Group
public import LeanK6.TensorNorms.WordNorms.Carry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Uniform concatenation bounds on word costs -/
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

theorem near (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z' : Form b hb Z) {A B : Letter.{0} t (read b)}
    (a : Form b hb A) (d' : Form b hb B) (f : Matrix V.V U.V (Local p))
    (g : Matrix Z.V W.V (Local p)) (x : Matrix B.V A.V (Local p))
    (hf : f ∈ arrows U.R V.R) (hg : g ∈ arrows W.R Z.R)
    (h : Same Q (bend hs (u.tensor w) (v.tensor z') (f ⊗ₖ g)) (bend hs a d' x)) :
    Fee (42*L.C) (Q.price γ u v f + Q.price γ w z' g) (Q.price γ a d' x) ∧
    Fee (42*L.C) (Q.price γ a d' x) (Q.price γ u v f + Q.price γ w z' g) := by
  constructor
  · exact ((L.tensor u v w z' f g).trans
      (L.folded hQ (u.tensor w) (v.tensor z') a d' h.forth)).widen (by linarith only [L.pos])
  · exact ((L.folded hQ a d' (u.tensor w) (v.tensor z') h.back).trans
      (s := 4*(5*L.C)) (L.tensor_upper u v w z' f g hf hg)).widen (by linarith only)

theorem append (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    {k m : ℕ} (a : Fin k → arrows U.R V.R) (c : Fin m → arrows U.R V.R) :
    Fee (42*L.C) ((words Q γ u v).cost a + (words Q γ u v).cost c)
        ((words Q γ u v).cost (Fin.append a c)) ∧
    Fee (42*L.C) ((words Q γ u v).cost (Fin.append a c))
        ((words Q γ u v).cost a + (words Q γ u v).cost c) :=
  L.near hQ (label u k) (label v k) (label u m) (label v m) (label u _) (label v _)
    _ _ _ (tower_mem a) (tower_mem c) (array_tensor hQ u v a c)

theorem coarse (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V) :
    Coarse (words Q γ u v) (ν p) (42*L.C) (22*L.C) where
  norm k := Q.price_norm γ (label u k) (label v k)
  paired f hf := by
    obtain ⟨E,hE⟩ := L.perfect V U
    have ne : E f ≠ 0 := (map_ne_zero_iff E E.injective).mpr hf
    obtain ⟨g,hg⟩ : ∃ g, E f g ≠ 0 := by
      by_contra! h
      exact ne (LinearMap.ext h)
    rw [hE,Matrix.trace_mul_comm] at hg
    apply paired_of_trace (words Q γ u v) (words Q γ v u) f g (ν p)
      (42*L.C) (by linarith only [L.pos]) (Matrix.trace (g.val*f.val)) hg
    · intro k
      rw [← tower_trace (b := b) (hb := hb) f g k,add_comm]
      exact (Q.price_comp γ (label u k) (label v k) (label u k)
        (tower b hb V U k (fun _ => g)) (tower b hb U V k (fun _ => f))).trans
        (Q.price_trace γ (label u k) _)
    · intro k m
      have h := (L.append hQ v u (fun _ : Fin k => g) (fun _ : Fin m => g)).1
      rw [append_const] at h
      exact h
  lower f g k m := (L.append hQ u v (fun _ : Fin k => f) (fun _ : Fin m => g)).1
  upper f g k m := (L.append hQ u v (fun _ : Fin k => f) (fun _ : Fin m => g)).2
  permute k a π := L.folded hQ (label u k) (label v k) (label u k) (label v k)
    (array_perm hQ u v a π).forth

end Central.Ledger
end LeanK6.Power.Half.Double
