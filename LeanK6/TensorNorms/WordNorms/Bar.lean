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

public import LeanK6.TensorNorms.WordNorms.Bound
public import LeanK6.TensorNorms.WordNorms.Prices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Matrix-block minima after forgetting the central structure

For the fixed orthonormal basis of each simple intertwiner space the
coordinate minimum agrees with the entry minimum by block_basis.
Composition then has zero error.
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
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    (Q : Central b hb N) (γ : Block.Realizes.{0} G z)
    {U V W Z : Letter.{0} t (read b)}


abbrev ci (u : Form b hb U) (i : Q.Cell γ u) := col (γ.actF U) (Q.cuts γ u) i
abbrev pr (u : Form b hb U) (i : Q.Cell γ u) := row (γ.actF U) (Q.cuts γ u) i

theorem sum_cells (u : Form b hb U) : ∑ i, Q.ci γ u i * Q.pr γ u i = 1 :=
  total _ _

theorem same_cell (u : Form b hb U) (i : Q.Cell γ u) :
    Q.pr γ u i * Q.ci γ u i = 1 := by
  rw [pr,ci,row_col _ _ i.1 i.2 i.2,ite_eq_left rfl]

theorem other_cell (u : Form b hb U) {i j : Q.Cell γ u} (h : i ≠ j) :
    Q.pr γ u i * Q.ci γ u j = 0 := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  by_cases h' : i = j
  · subst j
    rw [pr,ci,row_col,ite_eq_right]
    intro he
    exact h (by rw [he])
  exact row_col_off _ _ _ _ h'

abbrev Index (u : Form b hb U) (v : Form b hb V) :=
  (Σ i : Q.Cell γ v, Fin (d i.1)) × (Σ j : Q.Cell γ u, Fin (d j.1))

def part (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p))
    (i : Q.Cell γ v) (j : Q.Cell γ u) :=
  Q.pr γ v i * f * Q.ci γ u j

def chart (u : Form b hb U) (v : Form b hb V) :
    Matrix V.V U.V (Local p) →ₗ[Local p] (Q.Index γ u v → Local p) where
  toFun f a := Q.part γ u v f a.1.1 a.2.1 a.1.2 a.2.2
  map_add' := by
    intro f g
    funext a
    simp only [part,Matrix.mul_add,Matrix.add_mul,Pi.add_apply,Matrix.add_apply]
  map_smul' := by
    intro c f
    funext a
    simp only [RingHom.id_apply,part,Matrix.mul_smul,Matrix.smul_mul,Pi.smul_apply,Matrix.smul_apply]

theorem expand (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p)) :
    f = ∑ i, ∑ j, Q.ci γ v i * Q.part γ u v f i j * Q.pr γ u j := by
  conv_lhs => rw [← Matrix.one_mul f,← Matrix.mul_one f,← Q.sum_cells γ u,← Q.sum_cells γ v]
  simp only [part,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem chart_injective (u : Form b hb U) (v : Form b hb V) :
    Function.Injective (Q.chart γ u v) := by
  intro f g h
  have he (i j) : Q.part γ u v f i j = Q.part γ u v g i j := by
    ext k l
    exact congrFun h (⟨i,k⟩,⟨j,l⟩)
  rw [Q.expand γ u v f,Q.expand γ u v g]
  simp only [he]

def price (u : Form b hb U) (v : Form b hb V) := chartPrice (Q.chart γ u v)

theorem price_norm (u : Form b hb U) (v : Form b hb V) :
    IsNorm (ν p) (Q.price γ u v) :=
  chart_norm _ (Q.chart_injective γ u v)

theorem price_le (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p))
    (a : WithTop ℝ) :
    a ≤ Q.price γ u v f ↔ ∀ i j, Bound a (Q.part γ u v f i j) := by
  rw [price,chart_le]
  exact ⟨fun h i j k l => h (⟨i,k⟩,⟨j,l⟩),fun h a => h _ _ _ _⟩

/-- The (i,j) block is an intertwiner between the two fixed simple letters. -/
def homPart (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R)
    (i : Q.Cell γ v) (j : Q.Cell γ u) : arrows (γ.simpF j.1).R (γ.simpF i.1).R :=
  ⟨Q.part γ u v f.val i j,
    arrows.comp (arrows.comp (Q.row_mem γ v i).1 f.property) (Q.col_mem γ u j).1⟩

/-- The bases depend only on the pair of simples. For H-linear maps the coordinate minimum
gives the value prescribed in §6.1, including for an empty coordinate family. -/
theorem price_in_simple_bases :
    ∃ B : ∀ i j : Fin n, Basis (Fin (finrank (Local p)
      (arrows (γ.simpF j).R (γ.simpF i).R))) (Local p) (arrows (γ.simpF j).R (γ.simpF i).R),
      ∀ {U V} (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R) (a : WithTop ℝ),
      a ≤ Q.price γ u v f.val ↔
      ∀ (i : Q.Cell γ v) (j : Q.Cell γ u) k, a ≤ ν p ((B i.1 j.1).repr (Q.homPart γ u v f i j) k) := by
  choose B hB using fun i j : Fin n => block_basis (arrows (γ.simpF j).R (γ.simpF i).R)
  refine ⟨B, ?_⟩
  intro U V u v f a
  rw [Q.price_le]
  exact forall_congr' fun i => forall_congr' fun j =>
    hB _ _ (Q.homPart γ u v f i j) a

theorem block_bound (u : Form b hb U) (v : Form b hb V) (f : Matrix V.V U.V (Local p))
    (i j) : Bound (Q.price γ u v f) (Q.part γ u v f i j) :=
  (Q.price_le γ u v f _).mp le_rfl i j

theorem price_comp (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)
    (g : Matrix W.V V.V (Local p)) (f : Matrix V.V U.V (Local p)) :
    Q.price γ v w g + Q.price γ u v f ≤ Q.price γ u w (g*f) := by
  apply (Q.price_le γ u w _ _).mpr
  intro i j
  have he : Q.part γ u w (g*f) i j =
      ∑ k, Q.part γ v w g i k * Q.part γ u v f k j := by
    conv_lhs => rw [← Matrix.one_mul f,← Q.sum_cells γ v]
    simp only [part,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [he]
  exact Bound.sum fun k _ => (Q.block_bound γ v w g i k).mul (Q.block_bound γ u v f k j)

theorem price_trace (u : Form b hb U) (f : Matrix U.V U.V (Local p)) :
    Q.price γ u u f ≤ ν p (Matrix.trace f) := by
  have he : Matrix.trace f = ∑ i, Matrix.trace (Q.part γ u u f i i) := by
    conv_lhs => rw [← Matrix.one_mul f,← Q.sum_cells γ u,Matrix.sum_mul,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc,Matrix.trace_mul_comm]; rfl
  rw [he]
  exact value_sum fun i _ => (Q.block_bound γ u u f i i).trace

end Central
end LeanK6.Power.Half.Double
