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

public import LeanK6.TensorNorms.WordNorms.Bend
public import LeanK6.TensorNorms.WordNorms.Pair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The distortion of a structural move is uniform in its length -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central

def Fee (C : ℝ) (x y : WithTop ℝ) : Prop := x ≤ (C : WithTop ℝ) + y

namespace Fee
variable {r s : ℝ} {x y z x' y' : WithTop ℝ}

theorem refl (x : WithTop ℝ) : Fee 0 x x := by simp [Fee]

theorem trans (a : Fee r x y) (b : Fee s y z) : Fee (r+s) x z := by
  unfold Fee at *
  rw [WithTop.coe_add,add_assoc]
  exact a.trans (add_le_add_right b _)

theorem add (a : Fee r x y) (b : Fee s x' y') : Fee (r+s) (x+x') (y+y') := by
  unfold Fee at *
  rw [WithTop.coe_add,add_add_add_comm]
  exact add_le_add a b

theorem widen (a : Fee r x y) (h : r ≤ s) : Fee s x y := by
  exact le_trans a (add_le_add_left (WithTop.coe_le_coe.mpr h) _)

theorem enough (a : Fee r x y) (h : y ≤ z) : Fee r x z := by
  exact le_trans a (add_le_add_right h _)

theorem le (a : Fee r x y) : x ≤ (r : WithTop ℝ) + y := a

end Fee

namespace Ledger
open Wave
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
    (L : Q.Ledger γ)
    {U V W Z : Letter.{0} t (read b)}

variable {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {A B : Wave b hb}

theorem structural {u : Form b hb U} {v : Form b hb V} {f : Matrix V.V U.V (Local p)}
    (hf : Q.Support u v f) : Fee (2*L.C) 0 (Q.price γ u v f) := by
  obtain ⟨a,h⟩ := hf
  exact h.trans ((debt _).mp (L.central u v ⟨_,a⟩))

theorem tensor (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) (z' : Form b hb Z)
    (f : Matrix V.V U.V (Local p)) (g : Matrix Z.V W.V (Local p)) :
    Fee (5*L.C) (Q.price γ u v f + Q.price γ w z' g)
      (Q.price γ (u.tensor w) (v.tensor z') (f ⊗ₖ g)) :=
  L.tensor_lower u v w z' f g

theorem move (h : Move Q A B) :
    Fee (2*L.C) (Q.price γ .unit A.label A.vec) (Q.price γ .unit B.label B.vec) := by
  obtain ⟨m,hm,he⟩ := h
  have ht := ((L.structural hm).add (Fee.refl (Q.price γ .unit A.label A.vec))).enough
    (Q.price_comp γ .unit A.label B.label m A.vec)
  rwa [add_zero,zero_add,he] at ht

theorem bend_in (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (f : Matrix V.V U.V (Local p)) :
    Fee (9*L.C) (Q.price γ u v f)
      (Q.price γ .unit ((u.dual hs).tensor v) (bent f)) := by
  let i := (1 : Matrix U.V U.V (Local p))
  have ha := ((L.structural (hQ.ident (u.dual hs))).add (Fee.refl (Q.price γ u v f))).trans
    (L.tensor (u.dual hs) (u.dual hs) u v i f)
  have hh := (ha.add (L.structural (hQ.cup u))).enough (Q.price_comp γ .unit
    ((u.dual hs).tensor u) ((u.dual hs).tensor v) _ _)
  rw [bent_eq]
  simp only [zero_add,add_zero] at hh
  exact hh.widen (by linarith)

theorem bend_out (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (f : Matrix V.V U.V (Local p)) :
    Fee (11*L.C) (Q.price γ .unit ((u.dual hs).tensor v) (bent f)) (Q.price γ u v f) := by
  have ha := ((L.structural (hQ.ident u)).add
    (Fee.refl (Q.price γ .unit ((u.dual hs).tensor v) (bent f)))).trans
      (L.tensor u u .unit ((u.dual hs).tensor v) 1 (bent f))
  have hb' := (ha.add (L.structural (hQ.runit u).2)).enough
    (Q.price_comp γ u (u.tensor .unit) (u.tensor ((u.dual hs).tensor v)) _ _)
  have hc := ((L.structural (trim_support hQ u v)).add hb').enough
    (Q.price_comp γ u (u.tensor ((u.dual hs).tensor v)) v _ _)
  simp only [zero_add,add_zero] at hc
  conv => arg 3; rw [unbend f]
  exact hc.widen (by linarith)

set_option maxHeartbeats 2400000 in
theorem folded (hQ : Q.Ribbon hs) (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z' : Form b hb Z)
    {f : Matrix V.V U.V (Local p)} {g : Matrix Z.V W.V (Local p)}
    (h : Move Q (bend hs u v f) (bend hs w z' g)) :
    Fee (22*L.C) (Q.price γ u v f) (Q.price γ w z' g) :=
by
  have e := L.move h
  change Fee (2*L.C)
    (Q.price γ .unit ((u.dual hs).tensor v) (bent f))
    (Q.price γ .unit ((w.dual hs).tensor z') (bent g)) at e
  exact (((L.bend_in hQ u v f).trans e).trans (L.bend_out hQ w z' g)).widen
      (by linarith only)

end Ledger
end Central
end LeanK6.Power.Half.Double
