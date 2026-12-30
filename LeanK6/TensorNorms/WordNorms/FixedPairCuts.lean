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

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Power.Half.Double.Central
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots Matrix Module
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {n : ℕ} {d : Fin n → ℕ} [hd : ∀ i, NeZero (d i)] {z : Slot (BlockIx d) → Local p}
    {G : Generators t (read b) (matrixTable d)}
    (Q : Central b hb N) (γ : Block.Realizes.{0} G z)
    {U V : Letter.{0} t (read b)}

/-- Finite calibration only on the original Hom spaces between simples
of the fixed split double. -/
theorem small_simple_entries :
    ∃ C : ℝ, ∀ i j : Fin n, ∀ f : Maps (γ.simpF j) (γ.simpF i),
      Bound (((-C : ℝ) : WithTop ℝ) + Q.r (.atom (γ.simpF j)) (.atom (γ.simpF i)) f) f.val := by
  classical
  choose a ha using fun (x : Fin n × Fin n) =>
    distance (Q.norm (.atom (γ.simpF x.2)) (.atom (γ.simpF x.1)))
      (Maps (γ.simpF x.2) (γ.simpF x.1)).subtype Subtype.val_injective
  obtain ⟨C,hC⟩ := (Set.finite_range a).bddAbove
  exact ⟨C,fun i j f => (ha (i,j) f).mono
    (add_le_add (WithTop.coe_le_coe.mpr (neg_le_neg (hC (Set.mem_range_self (i,j))))) le_rfl)⟩

/-- Orthonormal cuts and composition-dual rows on one fixed word,
such as a simple object or a product of two simples. A finite list gives
the entry bounds, and the trace gap gives the row norm. -/
theorem fixed_cut_entries (u : Form b hb U) :
    ∃ C : ℝ, (∀ a : Q.Cell γ u, Bound ((-C : ℝ) : WithTop ℝ) (Q.ci γ u a)) ∧
      (∀ a : Q.Cell γ u, Bound ((-C : ℝ) : WithTop ℝ) (Q.pr γ u a)) ∧
      (∀ a : Q.Cell γ u, ((-C : ℝ) : WithTop ℝ) ≤
        Q.r u (.atom (γ.simpF a.1)) ⟨_,Q.row_mem γ u a⟩) := by
  let cf (s : Σ a : Q.Cell γ u, U.V × Fin (d a.1)) : WithTop ℝ :=
    ν p (Q.ci γ u s.1 s.2.1 s.2.2)
  let rf (s : Σ a : Q.Cell γ u, Fin (d a.1) × U.V) : WithTop ℝ :=
    ν p (Q.pr γ u s.1 s.2.1 s.2.2)
  obtain ⟨a,ha⟩ := common_lower cf
  obtain ⟨c,hc⟩ := common_lower rf
  obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp
    ((ν p).ne_top_iff.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Q.hN)))
  let C := max a (max c e)
  have hCa : a ≤ C := le_max_left _ _
  have hCc : c ≤ C := (le_max_left c e).trans (le_max_right _ _)
  have hw : ν p ((N : Local p)^2) ≤ (C : WithTop ℝ) := by
    rw [← he]
    exact WithTop.coe_le_coe.mpr ((le_max_right c e).trans (le_max_right _ _))
  refine ⟨C,?_,?_,?_⟩
  · exact fun x i j => (WithTop.coe_le_coe.mpr (neg_le_neg hCa)).trans (ha ⟨x,i,j⟩)
  · exact fun x i j => (WithTop.coe_le_coe.mpr (neg_le_neg hCc)).trans (hc ⟨x,i,j⟩)
  · intro i
    have h := ((LeanK6.Flag.nat_nonneg (ν p) _).trans (Q.row_value γ u i)).trans
      (add_le_add_left hw _)
    have h' := add_le_add_right h ((-C : ℝ) : WithTop ℝ)
    rwa [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h'

theorem fixed_part_value (u : Form b hb U) (v : Form b hb V) (f : Maps U V)
    (i : Q.Cell γ v) (j : Q.Cell γ u) (C : ℝ)
    (hr : ((-C : ℝ) : WithTop ℝ) ≤ Q.r v (.atom (γ.simpF i.1)) ⟨_,Q.row_mem γ v i⟩) :
    ∃ g : Maps (γ.simpF j.1) (γ.simpF i.1),
      g.val = Q.part γ u v f.val i j ∧
      ((-C : ℝ) : WithTop ℝ) + Q.r u v f ≤ Q.r (.atom (γ.simpF j.1)) (.atom (γ.simpF i.1)) g := by
  let rf : Maps U (γ.simpF i.1) :=
    ⟨_,Maps.comp (Q.row_mem γ v i) f.property⟩
  let g : Maps (γ.simpF j.1) (γ.simpF i.1) :=
    ⟨_,Maps.comp rf.property (Q.col_mem γ u j)⟩
  refine ⟨g,rfl,?_⟩
  have h := (add_le_add hr (le_refl (Q.r u v f))).trans
    (Q.comp u v (.atom (γ.simpF i.1)) ⟨_,Q.row_mem γ v i⟩ f)
  have h' := Q.comp (.atom (γ.simpF j.1)) u (.atom (γ.simpF i.1))
    rf ⟨_,Q.col_mem γ u j⟩
  rw [Q.col_value,add_zero] at h'
  exact h.trans h'

include γ hd in
/-- Lines 1250–52. Decompose both fixed words into simples and expand the maps between
simple summands in the chosen columns and rows. -/
theorem fixed_entries_through_simples (u : Form b hb U) (v : Form b hb V) :
    ∃ C : ℝ, ∀ f : Maps U V, Bound (((-C : ℝ) : WithTop ℝ) + Q.r u v f) f.val := by
  obtain ⟨c,hc⟩ := small_simple_entries Q γ
  obtain ⟨a,_,ha,_⟩ := fixed_cut_entries Q γ u
  obtain ⟨d',hd',_,hr⟩ := fixed_cut_entries Q γ v
  refine ⟨c + a + 2*d',fun f => ?_⟩
  rw [Q.expand γ u v f.val]
  refine Bound.sum fun i _ => Bound.sum fun j _ => ?_
  obtain ⟨g,hg,hg'⟩ := fixed_part_value Q γ u v f i j d' (hr i)
  have hg'' := (hc i.1 j.1 g).mono (add_le_add (le_refl (((-c : ℝ) : WithTop ℝ))) hg')
  have hm := ((hd' i).mul hg'').mul (ha j)
  rw [hg] at hm
  have ef :
      ((-d' : ℝ) : WithTop ℝ) +
        (((-c : ℝ) : WithTop ℝ) + (((-d' : ℝ) : WithTop ℝ) + Q.r u v f)) +
          ((-a : ℝ) : WithTop ℝ) =
      ((-(c + a + 2*d') : ℝ) : WithTop ℝ) + Q.r u v f := by
    calc
      _ = (((-c : ℝ) : WithTop ℝ) + ((-a : ℝ) : WithTop ℝ) +
        ((-d' : ℝ) : WithTop ℝ) + ((-d' : ℝ) : WithTop ℝ)) + Q.r u v f := by ac_rfl
      _ = _ := by
        simp only [← WithTop.coe_add]
        congr 1
        exact congrArg (fun x : ℝ => (x : WithTop ℝ)) (by ring)
  rwa [ef] at hm

end LeanK6.Power.Half.Double.Central
end
