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

public import LeanK6.TensorNorms.WordNorms.Atlas

@[expose] public section

/-!
# Uniform central row and column bounds from the trace gap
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

def colPrice (u : Form b hb U) (i : Fin n) :
    Split.Columns (γ.actF U) i → WithTop ℝ :=
  Q.r (.atom (γ.simpF i)) u ∘ γ.cp U i

def rowPrice (u : Form b hb U) (i : Fin n) :
    Split.Rows (γ.actF U) i → WithTop ℝ :=
  Q.r u (.atom (γ.simpF i)) ∘ γ.rp U i

theorem colNorm (u : Form b hb U) (i : Fin n) :
    IsNorm (ν p) (Q.colPrice γ u i) :=
  (Q.norm _ _).pullback (γ.cp U i).toLinearMap (γ.cp U i).injective

theorem price_gap (u : Form b hb U) (D : ∀ i, Cut ((γ.actF U).pieces.E i)) (i : Fin n) :
    PairingGap (ν p) (Q.colPrice γ u i) (Q.rowPrice γ u i)
      (Split.traceEquiv (γ.actF U) D i) (ν p ((N : Local p)^2)) := by
  let v : Form b hb _ := .atom (γ.simpF i)
  have h := Q.gap v u (γ.traceEquiv U D i) (γ.traceEquiv_apply U D i)
  have eq (f : Split.Rows (γ.actF U) i) (g : Split.Columns (γ.actF U) i) :
      γ.traceEquiv U D i (γ.rp U i f) (γ.cp U i g) =
        Split.traceEquiv (γ.actF U) D i f g := by
    rw [γ.traceEquiv_apply,Split.trace_apply]
    rfl
  have hc := (Q.colNorm γ u i).dual_iff (local_balls p) (ν_surjective p)
  have hm := (Q.norm v u).dual_iff (local_balls p) (ν_surjective p)
  refine ⟨fun f => (hc _ _).mpr (fun g => ?_),fun f => ?_⟩
  · rw [← eq]
    exact (hm _ _).mp (h.lower _) (γ.cp U i g)
  · refine le_trans ((hm _ _).mpr ?_) (h.upper (γ.rp U i f))
    intro y
    obtain ⟨g,rfl⟩ := (γ.cp U i).surjective y
    rw [eq]
    exact (hc _ _).mp le_rfl g

def cuts (u : Form b hb U) : ∀ i, Cut ((γ.actF U).pieces.E i) :=
  (Split.orthogonal_cuts (γ.actF U) (Q.colPrice γ u) (Q.colNorm γ u)
    (local_balls p) (ν_surjective p)).choose

theorem cuts_onb (u : Form b hb U) (i : Fin n) :
    IsONB (ν p) (Q.colPrice γ u i) (Split.colBasis (γ.actF U) (Q.cuts γ u) i) :=
  (Split.orthogonal_cuts (γ.actF U) (Q.colPrice γ u) (Q.colNorm γ u)
    (local_balls p) (ν_surjective p)).choose_spec i

abbrev Cell (u : Form b hb U) := Labels (γ.actF U) (Q.cuts γ u)

theorem col_mem (u : Form b hb U) (a : Q.Cell γ u) :
    col (γ.actF U) (Q.cuts γ u) a ∈ Maps (γ.simpF a.1) U := by
  rw [← γ.columns]
  exact Split.col_mem _ _ _

theorem row_mem (u : Form b hb U) (a : Q.Cell γ u) :
    row (γ.actF U) (Q.cuts γ u) a ∈ Maps U (γ.simpF a.1) := by
  rw [← γ.rows]
  exact Split.row_mem _ _ _

theorem col_value (u : Form b hb U) (a : Q.Cell γ u) :
    Q.r (.atom (γ.simpF a.1)) u ⟨_,Q.col_mem γ u a⟩ = 0 := by
  have he := (Q.cuts_onb γ u a.1).unit a.2
  rw [Split.colBasis_apply] at he
  exact he

theorem row_value (u : Form b hb U) (a : Q.Cell γ u) :
    ν p (d a.1 : Local p) ≤ ν p ((N : Local p)^2) +
      Q.r u (.atom (γ.simpF a.1)) ⟨_,Q.row_mem γ u a⟩ :=
  Split.row_value _ _ a.1 (Q.cuts_onb γ u a.1) (Q.price_gap γ u _ a.1) a.2

end Central
end LeanK6.Power.Half.Double
