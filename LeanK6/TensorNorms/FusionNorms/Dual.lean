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

public import LeanK6.TensorNorms.WordNorms.Dual
public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual
public import LeanK6.TensorNorms.FusionNorms.Ledger

@[expose] public section

/-!
# Dual estimates by the opposite trace pairing in K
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
section
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    (Q : Central 𝓚 N)
    {U V W Z : Letter.{0} t (read b)}


def place (u : Form b hb Λ U) (v : Form b hb Λ V) (i : Q.Cell v) (j : Q.Cell u)
    (A : Matrix ((Λ i.1).V) ((Λ j.1).V) (Local p)) :=
  Q.ci v i * A * Q.pr u j

theorem place_price (u : Form b hb Λ U) (v : Form b hb Λ V) (i : Q.Cell v) (j : Q.Cell u)
    {A : Matrix ((Λ i.1).V) ((Λ j.1).V) (Local p)}
    {r : WithTop ℝ} (h : Bound r A) : r ≤ Q.price u v (Q.place u v i j A) := by
  apply (Q.price_le u v _ _).mpr
  intro a b'
  rw [part,place,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (Q.pr u j)]
  by_cases hi : a = i
  · subst a
    rw [Q.same_cell,Matrix.one_mul]
    by_cases hj : j = b'
    · subst b'
      rw [Q.same_cell,Matrix.mul_one]
      exact h
    rw [Q.other_cell u hj,Matrix.mul_zero]
    exact Bound.zero
  rw [Q.other_cell v hi,Matrix.zero_mul,Matrix.zero_mul]
  exact Bound.zero

theorem place_trace (u : Form b hb Λ U) (v : Form b hb Λ V) (i : Q.Cell v) (j : Q.Cell u)
    (f : Matrix V.V U.V (Local p)) (A : Matrix ((Λ j.1).V) ((Λ i.1).V) (Local p)) :
    Matrix.trace (f * Q.place v u j i A) = Matrix.trace (A * Q.part u v f i j) := by
  simp only [place,part,Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

def under (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) := Q.price u v f.val

theorem under_norm (u : Form b hb Λ U) (v : Form b hb Λ V) :
    IsNorm (ν p) (Q.under u v) :=
  (Q.price_norm u v).restrict (arrows U.R V.R)

theorem under_trace (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : arrows U.R V.R) (g : arrows V.R U.R) :
    Q.under u v f + Q.under v u g ≤ ν p (Matrix.trace (f.val*g.val)) :=
  (Q.price_comp v u v f.val g.val).trans (Q.price_trace v _)

end
namespace Ledger
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    (L : Q.Ledger)
    {U V W Z : Letter.{0} t (read b)}


theorem dual_upper (u : Form b hb Λ U) (v : Form b hb Λ V)
    (e : arrows U.R V.R ≃ₗ[Local p] Dual (Local p) (arrows V.R U.R))
    (he : ∀ f g, e f g = Matrix.trace (f.val*g.val)) (f : arrows U.R V.R) :
    dual (ν p) (Q.under v u) (e f) ≤ (L.C : WithTop ℝ) + Q.under u v f := by
  let t := dual (ν p) (Q.under v u) (e f)
  have h : ((-L.C : ℝ) : WithTop ℝ) + t ≤ Q.price u v f.val := by
    apply (Q.price_le u v _ _).mpr
    intro i j a c
    obtain ⟨g,hg,ht⟩ := L.test j.1 i.1 a c
    let m : arrows V.R U.R :=
      ⟨Q.place v u j i g.val,
        arrows.comp (arrows.comp (𝓚.arr (Q.col_mem u j)) g.property) (𝓚.arr (Q.row_mem v i))⟩
    let z : arrows (Λ j.1).R (Λ i.1).R :=
      ⟨Q.part u v f.val i j,arrows.comp (arrows.comp (𝓚.arr (Q.row_mem v i)) f.property)
        (𝓚.arr (Q.col_mem u j))⟩
    have hm : ((-L.C : ℝ) : WithTop ℝ) ≤ Q.under v u m := Q.place_price v u j i hg
    have htest : e f m = z.val a c :=
      (he f m).trans ((Q.place_trace u v i j f.val g.val).trans (ht z))
    have hd := (Q.under_norm v u).dual_le (local_balls p) (ν_surjective p) (e f) m
    rw [htest] at hd
    rw [add_comm]
    exact (add_le_add_right hm _).trans hd
  have h' := add_le_add_right h (L.C : WithTop ℝ)
  rwa [← add_assoc,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add] at h'

end Ledger
end Central
end LeanK6.Power.Half.Double.Fus
