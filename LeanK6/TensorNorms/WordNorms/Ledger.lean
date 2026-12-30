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

public import LeanK6.TensorNorms.WordNorms.FixedPairCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The common finite constants in the coordinate inequalities

We estimate the entries of central maps between single and double
simple labels. The other finite table consists of trace tests for the
entries of the underlying ordinary intertwiners between simples.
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


abbrev Shape (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def small : Shape n → Letter.{0} t (read b)
  | .inl i => γ.simpF i
  | .inr (i,j) => Letter.tensor b hb (read_valid b hb) (γ.simpF i) (γ.simpF j)

def shape (a : Shape n) : Form b hb (small (hb := hb) γ a) :=
  match a with
  | .inl i => .atom (γ.simpF i)
  | .inr (i,j) => .tensor (.atom (γ.simpF i)) (.atom (γ.simpF j))

def Perfect (b : Basis ι (Local p) H) (_hb : Fits b t) : Prop :=
  ∀ U V : Letter.{0} t (read b), ∃ e : arrows V.R U.R ≃ₗ[Local p] Dual (Local p) (arrows U.R V.R),
    ∀ f g, e f g = Matrix.trace (f.val * g.val)

structure Ledger (Q : Central b hb N) (γ : Block.Realizes.{0} G z) where
  C : ℝ
  pos : 0 ≤ C
  perfect : Perfect b hb
  rows : ν p ((N : Local p)^2) ≤ C
  tiny : ∀ a b' (f : Maps (small (hb := hb) γ a) (small (hb := hb) γ b')),
    Bound (((-C : ℝ) : WithTop ℝ) + Q.r (shape γ a) (shape γ b') f) f.val
  test : ∀ i j (x : Fin (d j)) (y : Fin (d i)),
    ∃ g : arrows (γ.simpF j).R (γ.simpF i).R,
      Bound (((-C : ℝ) : WithTop ℝ)) g.val ∧
      ∀ f : arrows (γ.simpF i).R (γ.simpF j).R, Matrix.trace (g.val*f.val) = f.val x y

theorem table_entries (u : Form b hb U) (v : Form b hb V) :
    ∃ c : ℝ, ∀ f : Maps U V,
      Bound (((-c : ℝ) : WithTop ℝ) + Q.r u v f) f.val :=
  distance (Q.norm u v) (Maps U V).subtype Subtype.val_injective

omit [∀ i, NeZero (d i)] in
theorem tests (h : Perfect b hb) (i j : Fin n) :
    ∃ c : ℝ, ∀ (x : Fin (d j)) (y : Fin (d i)),
      ∃ g : arrows (γ.simpF j).R (γ.simpF i).R,
        Bound (((-c : ℝ) : WithTop ℝ)) g.val ∧
        ∀ f : arrows (γ.simpF i).R (γ.simpF j).R, Matrix.trace (g.val*f.val) = f.val x y := by
  obtain ⟨e,he⟩ := h (γ.simpF i) (γ.simpF j)
  let l (x : Fin (d j)) (y : Fin (d i)) : Dual (Local p) (arrows (γ.simpF i).R (γ.simpF j).R) :=
    { toFun := fun f => f.val x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (x y) := e.symm (l x y)
  obtain ⟨c,hc⟩ := common_lower
    (fun a : Fin (d j) × Fin (d i) × Fin (d i) × Fin (d j) =>
      ν p ((g a.1 a.2.1).val a.2.2.1 a.2.2.2))
  refine ⟨c,fun x y => ⟨g x y,fun a b' => hc (x,y,a,b'),fun f => ?_⟩⟩
  rw [← he]
  exact LinearMap.congr_fun (e.apply_symm_apply (l x y)) f

theorem ledger (h : Perfect b hb) : Nonempty (Q.Ledger γ) := by
  classical
  choose c hc using fun a b' : Shape n =>
    Q.fixed_entries_through_simples γ (shape γ a) (shape γ b')
  choose d' hd using fun i j : Fin n => tests γ h i j
  obtain ⟨r,hr⟩ := (Set.finite_range (fun a : Shape n × Shape n => c a.1 a.2)).bddAbove
  obtain ⟨s,hs⟩ := (Set.finite_range (fun a : Fin n × Fin n => d' a.1 a.2)).bddAbove
  obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp
    ((ν p).ne_top_iff.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Q.hN)))
  let C := max 0 (max q (max r s))
  refine ⟨C,le_max_left _ _,h,?_,?_,?_⟩
  · rw [← hq]
    exact WithTop.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _))
  · intro a b' f
    have h' : c a b' ≤ r := hr (Set.mem_range_self (a,b'))
    have hm : c a b' ≤ C := h'.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (hc a b' f).mono (add_le_add_left (WithTop.coe_le_coe.mpr (neg_le_neg hm)) _)
  · intro i j x y
    obtain ⟨g,hg,ht⟩ := hd i j x y
    have h' : d' i j ≤ s := hs (Set.mem_range_self (i,j))
    have hm : d' i j ≤ C := h'.trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨g,hg.mono (WithTop.coe_le_coe.mpr (neg_le_neg hm)),ht⟩

end Central
end LeanK6.Power.Half.Double
