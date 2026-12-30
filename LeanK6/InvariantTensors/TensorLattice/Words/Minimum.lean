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

public import LeanK6.InvariantTensors.TensorLattice.Words.Trace

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ}

local notation "K" => Local p

variable {m : ℕ} {U : Fin m → Letter.{0} t (read b)}
    {V : Letter.{0} t (read b)}

def column (f : Maps (State.sumWord U) V) (i : Fin m) : Maps (U i) V :=
  ⟨f.val * insertCell U i,Maps.comp f.property (insert_maps U i)⟩

def row (f : Maps V (State.sumWord U)) (i : Fin m) : Maps V (U i) :=
  ⟨removeCell U i * f.val,Maps.comp (remove_maps U i) f.property⟩

structure SumMinimum (r : NormFamily b hb) : Prop where
  source : ∀ {m} {U : Fin m → Letter.{0} t (read b)} {V}
    (u : ∀ i, Form b hb (U i)) (v : Form b hb V) (f : Maps (State.sumWord U) V),
      r (.sum u) v f = Finset.univ.inf fun i => r (u i) v (column f i)
  target : ∀ {m} {U : Fin m → Letter.{0} t (read b)} {V}
    (v : Form b hb V) (u : ∀ i, Form b hb (U i)) (f : Maps V (State.sumWord U)),
      r v (.sum u) f = Finset.univ.inf fun i => r v (u i) (row f i)

theorem SumMinimum.both {r : NormFamily b hb} (h : SumMinimum r) {n : ℕ}
    {W : Fin n → Letter.{0} t (read b)}
    (u : ∀ i, Form b hb (U i)) (w : ∀ j, Form b hb (W j))
    (f : Maps (State.sumWord U) (State.sumWord W)) :
    r (.sum u) (.sum w) f =
      Finset.univ.inf fun j => Finset.univ.inf fun i => r (u i) (w j) (AllWords.entry f j i) := by
  rw [h.target]
  simp_rw [h.source]
  rfl

theorem sum_minimum (Q : Central b hb N) (R : Q.Ribbon hs) : SumMinimum Q.r where
  source := by
    intro m U V u v f
    apply le_antisymm
    · refine Finset.le_inf fun i _ => ?_
      obtain ⟨hi,h⟩ := R.inc u i
      exact (le_add_of_nonneg_right h).trans (Q.comp (u i) (.sum u) v f ⟨_,hi⟩)
    let g : Fin m → Maps (State.sumWord U) V := fun i =>
      ⟨(column f i).val * removeCell U i,Maps.comp (column f i).property (remove_maps U i)⟩
    have he : ∑ i, g i = f := by
      apply Subtype.ext
      simp only [g,column,Submodule.coe_sum,Matrix.mul_assoc,← Matrix.mul_sum,cells_total,
        Matrix.mul_one]
    conv_rhs => rw [← he]
    refine (Q.norm _ _).sum fun i hi => ?_
    obtain ⟨hp,h⟩ := R.proj u i
    exact (Finset.inf_le hi).trans ((le_add_of_nonneg_right h).trans
      (Q.comp (.sum u) (u i) v (column f i) ⟨_,hp⟩))
  target := by
    intro m U V v u f
    apply le_antisymm
    · refine Finset.le_inf fun i _ => ?_
      obtain ⟨hp,h⟩ := R.proj u i
      exact (le_add_of_nonneg_left h).trans (Q.comp v (.sum u) (u i) ⟨_,hp⟩ f)
    let g : Fin m → Maps V (State.sumWord U) := fun i =>
      ⟨insertCell U i * (row f i).val,Maps.comp (insert_maps U i) (row f i).property⟩
    have he : ∑ i, g i = f := by
      apply Subtype.ext
      simp only [g,row,Submodule.coe_sum,← Matrix.mul_assoc,← Matrix.sum_mul,cells_total,
        Matrix.one_mul]
    conv_rhs => rw [← he]
    refine (Q.norm _ _).sum fun i hi => ?_
    obtain ⟨hi',h⟩ := R.inc u i
    exact (Finset.inf_le hi).trans ((le_add_of_nonneg_left h).trans
      (Q.comp v (u i) (.sum u) ⟨_,hi'⟩ (row f i)))

end LeanK6.Divisibility.SimpleWords
