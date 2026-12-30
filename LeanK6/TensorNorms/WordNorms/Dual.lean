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
public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Opposite-block tests for the trace bound
-/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central
section
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    (Q : Central b hb N) (γ : Block.Realizes.{0} G z)
    {U V W Z : Letter.{0} t (read b)}


def place (u : Form b hb U) (v : Form b hb V) (i : Q.Cell γ v) (j : Q.Cell γ u)
    (A : Matrix (Fin (d i.1)) (Fin (d j.1)) (Local p)) :=
  Q.ci γ v i * A * Q.pr γ u j

theorem place_price (u : Form b hb U) (v : Form b hb V) (i : Q.Cell γ v) (j : Q.Cell γ u)
    {A : Matrix (Fin (d i.1)) (Fin (d j.1)) (Local p)}
    {r : WithTop ℝ} (h : Bound r A) : r ≤ Q.price γ u v (Q.place γ u v i j A) := by
  apply (Q.price_le γ u v _ _).mpr
  intro a b'
  rw [part,place,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (Q.pr γ u j)]
  by_cases hi : a = i
  · subst a
    rw [Q.same_cell,Matrix.one_mul]
    by_cases hj : j = b'
    · subst b'
      rw [Q.same_cell,Matrix.mul_one]
      exact h
    rw [Q.other_cell γ u hj,Matrix.mul_zero]
    exact Bound.zero
  rw [Q.other_cell γ v hi,Matrix.zero_mul,Matrix.zero_mul]
  exact Bound.zero

theorem place_trace (u : Form b hb U) (v : Form b hb V) (i : Q.Cell γ v) (j : Q.Cell γ u)
    (f : Matrix V.V U.V (Local p)) (A : Matrix (Fin (d j.1)) (Fin (d i.1)) (Local p)) :
    Matrix.trace (f * Q.place γ v u j i A) = Matrix.trace (A * Q.part γ u v f i j) := by
  simp only [place,part,Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

def under (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R) := Q.price γ u v f.val

theorem under_norm (u : Form b hb U) (v : Form b hb V) :
    IsNorm (ν p) (Q.under γ u v) :=
  (Q.price_norm γ u v).restrict (arrows U.R V.R)

theorem under_trace (u : Form b hb U) (v : Form b hb V)
    (f : arrows U.R V.R) (g : arrows V.R U.R) :
    Q.under γ u v f + Q.under γ v u g ≤ ν p (Matrix.trace (f.val*g.val)) :=
  (Q.price_comp γ v u v f.val g.val).trans (Q.price_trace γ v _)

end
namespace Ledger
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    {Q : Central b hb N} {γ : Block.Realizes.{0} G z}
    (L : Q.Ledger γ)
    {U V W Z : Letter.{0} t (read b)}


theorem dual_upper (u : Form b hb U) (v : Form b hb V)
    (e : arrows U.R V.R ≃ₗ[Local p] Dual (Local p) (arrows V.R U.R))
    (he : ∀ f g, e f g = Matrix.trace (f.val*g.val)) (f : arrows U.R V.R) :
    dual (ν p) (Q.under γ v u) (e f) ≤ (L.C : WithTop ℝ) + Q.under γ u v f := by
  let t := dual (ν p) (Q.under γ v u) (e f)
  have h : ((-L.C : ℝ) : WithTop ℝ) + t ≤ Q.price γ u v f.val := by
    apply (Q.price_le γ u v _ _).mpr
    intro i j a c
    obtain ⟨g,hg,ht⟩ := L.test j.1 i.1 a c
    let m : arrows V.R U.R :=
      ⟨Q.place γ v u j i g.val,
        arrows.comp (arrows.comp (Q.col_mem γ u j).1 g.property) (Q.row_mem γ v i).1⟩
    let z : arrows (γ.simpF j.1).R (γ.simpF i.1).R :=
      ⟨Q.part γ u v f.val i j,arrows.comp (arrows.comp (Q.row_mem γ v i).1 f.property)
        (Q.col_mem γ u j).1⟩
    have hm : ((-L.C : ℝ) : WithTop ℝ) ≤ Q.under γ v u m := Q.place_price γ v u j i hg
    have htest : e f m = z.val a c :=
      (he f m).trans ((Q.place_trace γ u v i j f.val g.val).trans (ht z))
    have hd := (Q.under_norm γ v u).dual_le (local_balls p) (ν_surjective p) (e f) m
    rw [htest] at hd
    rw [add_comm]
    exact (add_le_add_right hm _).trans hd
  have h' := add_le_add_right h (L.C : WithTop ℝ)
  rwa [← add_assoc,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add] at h'

end Ledger
end Central
end LeanK6.Power.Half.Double
