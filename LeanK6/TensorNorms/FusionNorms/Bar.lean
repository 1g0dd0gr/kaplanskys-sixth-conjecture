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

public import LeanK6.TensorNorms.WordNorms.Bar
public import LeanK6.TensorNorms.FusionNorms.Cells
public import LeanK6.TensorNorms.FusionNorms.Bound

@[expose] public section

/-!
# Matrix blocks of morphisms between words in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    (Q : Central 𝓚 N)
    {U V W Z : Letter.{0} t (read b)}


abbrev Index (u : Form b hb Λ U) (v : Form b hb Λ V) :=
  (Σ i : Q.Cell v, (Λ i.1).V) × (Σ j : Q.Cell u, (Λ j.1).V)

def part (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p))
    (i : Q.Cell v) (j : Q.Cell u) :=
  Q.pr v i * f * Q.ci u j

def chart (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Matrix V.V U.V (Local p) →ₗ[Local p] (Q.Index u v → Local p) where
  toFun f a := Q.part u v f a.1.1 a.2.1 a.1.2 a.2.2
  map_add' := by
    intro f g
    funext a
    simp only [part,Matrix.mul_add,Matrix.add_mul,Pi.add_apply,Matrix.add_apply]
  map_smul' := by
    intro c f
    funext a
    simp only [RingHom.id_apply,part,Matrix.mul_smul,Matrix.smul_mul,Pi.smul_apply,Matrix.smul_apply]

theorem expand (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) :
    f = ∑ i, ∑ j, Q.ci v i * Q.part u v f i j * Q.pr u j := by
  conv_lhs => rw [← Matrix.one_mul f,← Matrix.mul_one f,← Q.sum_cells u,← Q.sum_cells v]
  simp only [part,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem chart_injective (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Function.Injective (Q.chart u v) := by
  intro f g h
  have he (i j) : Q.part u v f i j = Q.part u v g i j := by
    ext k l
    exact congrFun h (⟨i,k⟩,⟨j,l⟩)
  rw [Q.expand u v f,Q.expand u v g]
  simp only [he]

def price (u : Form b hb Λ U) (v : Form b hb Λ V) := chartPrice (Q.chart u v)

theorem price_norm (u : Form b hb Λ U) (v : Form b hb Λ V) :
    IsNorm (ν p) (Q.price u v) :=
  chart_norm _ (Q.chart_injective u v)

theorem price_le (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p))
    (a : WithTop ℝ) :
    a ≤ Q.price u v f ↔ ∀ i j, Bound a (Q.part u v f i j) := by
  rw [price,chart_le]
  exact ⟨fun h i j k l => h (⟨i,k⟩,⟨j,l⟩),fun h a => h _ _ _ _⟩

/-- The (i,j) block is an intertwiner between the two fixed simple letters. -/
def homPart (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R)
    (i : Q.Cell v) (j : Q.Cell u) : arrows (Λ j.1).R (Λ i.1).R :=
  ⟨Q.part u v f.val i j,
    arrows.comp (arrows.comp (𝓚.arr (Q.row_mem v i)) f.property) (𝓚.arr (Q.col_mem u j))⟩

/-- The bases depend only on the pair of simples. For H-linear maps the coordinate minimum
gives the value prescribed in §6.1, including for an empty coordinate family. -/
theorem price_in_simple_bases :
    ∃ B : ∀ i j : Sm, Basis (Fin (finrank (Local p)
      (arrows (Λ j).R (Λ i).R))) (Local p) (arrows (Λ j).R (Λ i).R),
      ∀ {U V} (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) (a : WithTop ℝ),
      a ≤ Q.price u v f.val ↔
      ∀ (i : Q.Cell v) (j : Q.Cell u) k, a ≤ ν p ((B i.1 j.1).repr (Q.homPart u v f i j) k) := by
  choose B hB using fun i j : Sm => block_basis (arrows (Λ j).R (Λ i).R)
  refine ⟨B, ?_⟩
  intro U V u v f a
  rw [Q.price_le]
  exact forall_congr' fun i => forall_congr' fun j =>
    hB _ _ (Q.homPart u v f i j) a

theorem block_bound (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p))
    (i j) : Bound (Q.price u v f) (Q.part u v f i j) :=
  (Q.price_le u v f _).mp le_rfl i j

theorem price_comp (u : Form b hb Λ U) (v : Form b hb Λ V) (w : Form b hb Λ W)
    (g : Matrix W.V V.V (Local p)) (f : Matrix V.V U.V (Local p)) :
    Q.price v w g + Q.price u v f ≤ Q.price u w (g*f) := by
  apply (Q.price_le u w _ _).mpr
  intro i j
  have he : Q.part u w (g*f) i j =
      ∑ k, Q.part v w g i k * Q.part u v f k j := by
    conv_lhs => rw [← Matrix.one_mul f,← Q.sum_cells v]
    simp only [part,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
  rw [he]
  exact Bound.sum fun k _ => (Q.block_bound v w g i k).mul (Q.block_bound u v f k j)

theorem price_trace (u : Form b hb Λ U) (f : Matrix U.V U.V (Local p)) :
    Q.price u u f ≤ ν p (Matrix.trace f) := by
  have he : Matrix.trace f = ∑ i, Matrix.trace (Q.part u u f i i) := by
    conv_lhs => rw [← Matrix.one_mul f,← Q.sum_cells u,Matrix.sum_mul,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc,Matrix.trace_mul_comm]; rfl
  rw [he]
  exact value_sum fun i _ => (Q.block_bound u u f i i).trace

end Central
end LeanK6.Power.Half.Double.Fus
