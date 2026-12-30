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

public import LeanK6.TensorNorms.WordNorms.Allowance
public import LeanK6.TensorNorms.WordNorms.Dual
public import LeanK6.Divisibility.TensorPowers.TensorDefect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The tensor cost is additive up to a uniform error

Use the finite changes of basis for the lower estimate. For the upper
estimate use the opposite trace pairing on spaces of intertwiners.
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
variable {I X Y Z W : Type} {K : Type} [Field K]

theorem sum_tensor [Fintype I] (f : I → Matrix Y X K) (A : Matrix Z W K) :
    (∑ i, f i) ⊗ₖ A = ∑ i, f i ⊗ₖ A := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem tensor_sum [Fintype I] (A : Matrix Z W K) (f : I → Matrix Y X K) :
    A ⊗ₖ (∑ i, f i) = ∑ i, A ⊗ₖ f i := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

theorem debt {x y : WithTop ℝ} (c : ℝ) :
    ((-c : ℝ) : WithTop ℝ) + x ≤ y ↔ x ≤ (c : WithTop ℝ) + y := by
  constructor
  · intro h
    have h' := add_le_add_right h (c : WithTop ℝ)
    rwa [← add_assoc,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add] at h'
  · intro h
    have h' := add_le_add_right h ((-c : ℝ) : WithTop ℝ)
    rwa [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h'

theorem add_inf {s : I → WithTop ℝ} {a b t : WithTop ℝ}
    (h : ∀ x, x ≤ a ↔ ∀ i, x ≤ s i) (k : ∀ i, t ≤ b + s i) : t ≤ b + a := by
  cases b using WithTop.recTopCoe with
  | top => rw [WithTop.top_add]; exact le_top
  | coe c => exact (debt c).mp ((h _).mpr fun i => (debt c).mpr (k i))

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


theorem tensor_lower (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z' : Form b hb Z)
    (f : Matrix V.V U.V (Local p)) (g : Matrix Z.V W.V (Local p)) :
    Q.price γ u v f + Q.price γ w z' g ≤ ((5*L.C : ℝ) : WithTop ℝ) +
      Q.price γ (u.tensor w) (v.tensor z') (f ⊗ₖ g) := by
  rw [← debt]
  apply (Q.price_le γ (u.tensor w) (v.tensor z') _ _).mpr
  intro k l
  unfold part
  conv => arg 2; rw [Q.expand γ u v f,Q.expand γ w z' g]
  simp only [sum_tensor,tensor_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Bound.sum fun a _ => Bound.sum fun c _ => Bound.sum fun i _ => Bound.sum fun j _ => ?_
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]
  have hm := ((L.from_pair v z' i a k).mul
    ((Q.block_bound γ u v f i j).tensor (Q.block_bound γ w z' g a c))).mul
      (L.to_pair u w j c l)
  rw [show -(5*L.C) = -(2*L.C)+ -(3*L.C) by ring,WithTop.coe_add,
    add_right_comm _ ((-(3*L.C) : ℝ) : WithTop ℝ)]
  simpa only [Matrix.mul_assoc] using hm


/-- Testing the dual norm with tensors of opposite maps gives the upper bound on the
morphism spaces (§6.1). -/
theorem tensor_upper (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z' : Form b hb Z)
    (f : Matrix V.V U.V (Local p)) (g : Matrix Z.V W.V (Local p))
    (hf : f ∈ arrows U.R V.R) (hg : g ∈ arrows W.R Z.R) :
    Q.price γ (u.tensor w) (v.tensor z') (f ⊗ₖ g) ≤
      ((4*(5*L.C) : ℝ) : WithTop ℝ) + (Q.price γ u v f + Q.price γ w z' g) := by
  let T := Letter.tensor b hb (read_valid b hb)
  let a : arrows U.R V.R := ⟨f,hf⟩
  let c : arrows W.R Z.R := ⟨g,hg⟩
  let ac : arrows (T U W).R (T V Z).R :=
    ⟨f ⊗ₖ g, arrows.tensor (read_valid b hb) hf hg⟩
  let op (x : arrows V.R U.R) (y : arrows Z.R W.R) :
      arrows (T V Z).R (T U W).R :=
    ⟨x.val ⊗ₖ y.val, arrows.tensor (read_valid b hb) x.property y.property⟩
  obtain ⟨e,he⟩ := L.perfect V U
  obtain ⟨e',he'⟩ := L.perfect Z W
  obtain ⟨E,hE⟩ := L.perfect (T V Z) (T U W)
  have mul (x : arrows V.R U.R) (y : arrows Z.R W.R) :
      E ac (op x y) = e a x * e' c y := by
    rw [hE, he, he']
    change Matrix.trace ((f ⊗ₖ g) * (x.val ⊗ₖ y.val)) =
      Matrix.trace (f * x.val) * Matrix.trace (g * y.val)
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have bound : (L.C : WithTop ℝ) ≤ ((5*L.C : ℝ) : WithTop ℝ) :=
    WithTop.coe_le_coe.mpr (by linarith only [L.pos])
  apply tensor_four_cost (Q.under_norm γ v u) (Q.under_norm γ z' w)
    (Q.under_norm γ (v.tensor z') (u.tensor w))
    (local_balls p) (ν_surjective p) op (5*L.C)
    (fun x y => L.tensor_lower v u z' w x.val y.val)
    (e a) (e' c) (E ac) mul
  · exact (L.dual_upper u v e he a).trans (add_le_add_left bound _)
  · exact (L.dual_upper w z' e' he' c).trans (add_le_add_left bound _)
  · have h0 : (0 : WithTop ℝ) ≤ ((5*L.C : ℝ) : WithTop ℝ) :=
      (WithTop.coe_nonneg.mpr L.pos).trans bound
    refine le_trans ?_ (le_add_of_nonneg_left h0)
    apply ((Q.under_norm γ (v.tensor z') (u.tensor w)).dual_iff
      (local_balls p) (ν_surjective p) (E ac) _).mpr
    intro x
    rw [hE]
    exact Q.under_trace γ (u.tensor w) (v.tensor z') ac x

end Ledger
end Central
end LeanK6.Power.Half.Double
