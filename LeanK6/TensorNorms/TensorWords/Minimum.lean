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

public import LeanK6.Divisibility.TensorProducts.CoverSum

/-! # The minimum formula for direct sums (§5.4 and §6.1) -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p

open LeanK6.TraceBounds.External LeanK6.Flag.TensorSlots
variable {X Y Z T : Letter.{0} t (read b)}
    {Q : Central b hb N} {u : Form b hb X} {v : Form b hb Y}
    {w : Form b hb Z} {z : Form b hb T}

/-- Pre- and post-composition with integral structure maps preserve lower bounds. -/
theorem sandwich (f : Maps X Y) {a : Matrix T.V Y.V K} {c : Matrix X.V Z.V K}
    (ha : Q.Support v z a) (hc : Q.Support w u c)
    (h : a * f.val * c ∈ Maps Z T) :
    Q.r u v f ≤ Q.r w z ⟨a * f.val * c,h⟩ := by
  obtain ⟨ha,a0⟩ := ha
  obtain ⟨hc,c0⟩ := hc
  have left := (le_add_of_nonneg_left a0).trans (Q.comp u v z ⟨a,ha⟩ f)
  exact (left.trans (le_add_of_nonneg_right c0)).trans
    (Q.comp w u z ⟨_,Maps.comp ha f.property⟩ ⟨c,hc⟩)

variable {n m : ℕ} {U : Fin n → Letter.{0} t (read b)} {V : Fin m → Letter.{0} t (read b)}

def entry (f : Maps (State.sumWord U) (State.sumWord V)) (j : Fin m) (i : Fin n) :
    Maps (U i) (V j) :=
  ⟨removeCell V j * f.val * insertCell U i,
    Maps.comp (Maps.comp (remove_maps V j) f.property) (insert_maps U i)⟩

def component (f : Maps (State.sumWord U) (State.sumWord V)) (j : Fin m) (i : Fin n) :
    Maps (State.sumWord U) (State.sumWord V) :=
  ⟨insertCell V j * (entry f j i).val * removeCell U i,
    Maps.comp (Maps.comp (insert_maps V j) (entry f j i).property) (remove_maps U i)⟩

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem components_total (f : Maps (State.sumWord U) (State.sumWord V)) :
    ∑ j, ∑ i, component f j i = f := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,component,entry]
  calc
    _ = (∑ j, insertCell V j * removeCell V j) * f.val *
        (∑ i, insertCell U i * removeCell U i) := by
      rw [Matrix.sum_mul,Matrix.sum_mul]
      simp only [Matrix.mul_sum,Matrix.mul_assoc]
    _ = _ := by rw [cells_total,cells_total,Matrix.one_mul,Matrix.mul_one]

/-- For empty direct sums the infimum is top, the norm of the zero map. -/
theorem sum_minimum (R : Q.Ribbon hs)
    (u : ∀ i, Form b hb (U i)) (v : ∀ j, Form b hb (V j))
    (f : Maps (State.sumWord U) (State.sumWord V)) :
    Q.r (.sum u) (.sum v) f =
      Finset.univ.inf fun j => Finset.univ.inf fun i => Q.r (u i) (v j) (entry f j i) := by
  apply le_antisymm
  · exact Finset.le_inf fun j _ => Finset.le_inf fun i _ =>
      sandwich f (R.proj v j) (R.inc u i) (entry f j i).property
  · conv_rhs => rw [← components_total f]
    refine (Q.norm _ _).sum fun j hj => (Q.norm _ _).sum fun i hi => ?_
    refine (Finset.inf_le hj).trans ((Finset.inf_le hi).trans ?_)
    exact sandwich (entry f j i) (R.inc v j) (R.proj u i) (component f j i).property

end LeanK6.AllWords
