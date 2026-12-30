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

public import LeanK6.TensorNorms.SimpleObjects.Data
public import LeanK6.InvariantTensors.FusionRules.Coordinates

/-!
# The associator between the two  trivalent trees
-/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
open LeanK6.Flag.TensorSlots LeanK6.Fusion LeanK6.Rigidity
open scoped Kronecker

variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] [CharZero K] (T : Data b hb hs S)

abbrev pair (a c : S) := tensor b hb (T.L a) (T.L c)
abbrev triple (a c d : S) := tensor b hb (T.L a) (T.pair c d)

theorem end_scalar (a : S) (M : Matrix (T.V a) (T.V a) K)
    (h : M ∈ Maps (T.L a) (T.L a)) :
    M = M (Decomp.point T.family a) (Decomp.point T.family a) • 1 := by
  obtain ⟨z,hz⟩ := T.family.schur a M h
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem L_mem (a c d e : S) (i : T.rules.Left a c d e) :
    T.trivalent.L a c d e i ∈ Maps (T.L e) (T.triple a c d) := by
  obtain ⟨f,j,r⟩ := i
  have h := Maps.comp (T.legal (.assoc (.atom (T.L a)) (.atom (T.L c)) (.atom (T.L d))))
    (Maps.comp (Maps.tensor b hb ((T.decomp a c).hu f j) (Maps.ident (T.L d)))
      ((T.decomp f d).hu e r))
  rw [perm_mul_mat] at h
  exact h

theorem Q_mem (a c d e : S) (i : T.rules.Left a c d e) :
    T.trivalent.Q a c d e i ∈ Maps (T.triple a c d) (T.L e) := by
  obtain ⟨f,j,r⟩ := i
  have h := Maps.comp (Maps.comp ((T.decomp f d).hp e r)
    (Maps.tensor b hb ((T.decomp a c).hp f j) (Maps.ident (T.L d))))
    (T.legal (.assocInv (.atom (T.L a)) (.atom (T.L c)) (.atom (T.L d))))
  rw [mul_perm_mat] at h
  exact h

theorem R_mem (a c d e : S) (i : T.rules.Right a c d e) :
    T.trivalent.R a c d e i ∈ Maps (T.L e) (T.triple a c d) :=
  Maps.comp (Maps.tensor b hb (Maps.ident (T.L a)) ((T.decomp c d).hu i.1 i.2.1))
    ((T.decomp a i.1).hu e i.2.2)

theorem P_mem (a c d e : S) (i : T.rules.Right a c d e) :
    T.trivalent.P a c d e i ∈ Maps (T.triple a c d) (T.L e) :=
  Maps.comp ((T.decomp a i.1).hp e i.2.2)
    (Maps.tensor b hb (Maps.ident (T.L a)) ((T.decomp c d).hp i.1 i.2.1))

def associator : T.rules.Associator K where
  m a c d e := Matrix.of fun j i =>
    (T.trivalent.P a c d e j * T.trivalent.L a c d e i)
      (Decomp.point T.family e) (Decomp.point T.family e)
  inv a c d e := Matrix.of fun i j =>
    (T.trivalent.Q a c d e i * T.trivalent.R a c d e j)
      (Decomp.point T.family e) (Decomp.point T.family e)

theorem fits : T.trivalent.Fits T.associator := by
  apply T.trivalent.fits_of_schur
  · intro a c d e j i
    exact T.end_scalar e _ (Maps.comp (T.P_mem _ _ _ _ j) (T.L_mem _ _ _ _ i))
  · intro a c d e i j
    exact T.end_scalar e _ (Maps.comp (T.Q_mem _ _ _ _ i) (T.R_mem _ _ _ _ j))
  · intro a c d e f h j i
    exact T.family.off f e (Ne.symm h) _ (Maps.comp (T.P_mem _ _ _ _ j) (T.L_mem _ _ _ _ i))

end LeanK6.Simple.Data
