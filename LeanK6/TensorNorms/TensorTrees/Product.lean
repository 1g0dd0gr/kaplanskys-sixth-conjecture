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

public import LeanK6.TensorNorms.TensorTrees.Frame
public import LeanK6.InvariantTensors.FusionRules.Triple

/-! # Grafting two trees by the chosen trivalent inclusions and projections -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.Frame
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] Letter.tensor Copies.product Copies.family
set_option maxHeartbeats 250000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} [Fintype S] [DecidableEq S]
    {L : S → Letter.{0} t (read b)} {X Y : Letter.{0} t (read b)}
    {A B : Copies S} {m : S → S → S → ℕ}
    (C : Family L) (D : ∀ a c, Frame (Copies.family (m a c)) L (tensor b hb (L a) (L c)))
    (P : Frame A L X) (Q : Frame B L Y)

abbrev col (a c d : S) (i : Fin (m a c d)) :
    Matrix ((L a).V × (L c).V) (L d).V K := (D a c).u d i

abbrev row (a c d : S) (i : Fin (m a c d)) :
    Matrix (L d).V ((L a).V × (L c).V) K := (D a c).p d i

theorem rc (a c d : S) (i j : Fin (m a c d)) :
    row D a c d i * col D a c d j = if i = j then 1 else 0 :=
  (D a c).dual d i j

theorem cr (a c : S) : ∑ d, ∑ i, col D a c d i * row D a c d i = 1 :=
  (D a c).complete

def inT (d : S) (i : (A.product B m).I d) :
    Matrix (X.V × Y.V) (L d).V K :=
  (P.u i.1 i.2.2.1 ⊗ₖ Q.u i.2.1 i.2.2.2.1) * col D i.1 i.2.1 d i.2.2.2.2

def outT (d : S) (i : (A.product B m).I d) :
    Matrix (L d).V (X.V × Y.V) K :=
  row D i.1 i.2.1 d i.2.2.2.2 * (P.p i.1 i.2.2.1 ⊗ₖ Q.p i.2.1 i.2.2.2.1)

include C in
theorem product_dual (d : S) (l r : (A.product B m).I d) :
    outT D P Q d l * inT D P Q d r = if l = r then 1 else 0 := by
  obtain ⟨a,c,i,j,k⟩ := l
  obtain ⟨a',c',i',j',k'⟩ := r
  simp only [outT,inT]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _),← mul_kronecker_mul]
  by_cases ha : a = a'
  · subst a'
    by_cases hc : c = c'
    · subst c'
      rw [P.dual,Q.dual]
      by_cases hh : (i,j,k) = (i',j',k')
      · obtain ⟨rfl,rfl,rfl⟩ := (show i = i' ∧ j = j' ∧ k = k' by simpa using hh)
        simp [rc]
      · have hn : (⟨a,c,i,j,k⟩ : (A.product B m).I d) ≠ ⟨a,c,i',j',k'⟩ := by
          intro h
          have h' := eq_of_heq (Sigma.mk.inj h).2
          exact hh (eq_of_heq (Sigma.mk.inj h').2)
        rw [ite_eq_right hn]
        by_cases hi : i = i'
        · subst i'
          by_cases hj : j = j'
          · subst j'
            have hk : k ≠ k' := fun he => hh (by rw [he])
            simp [rc,hk]
          · simp [hj]
        · simp [hi]
    · have hn : (⟨a,c,i,j,k⟩ : (A.product B m).I d) ≠ ⟨a,c',i',j',k'⟩ := by
        intro he
        exact hc (congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj he).2))
      rw [ite_eq_right hn,Q.disjoint C c c' hc,kronecker_zero,Matrix.zero_mul,Matrix.mul_zero]
  · have hn : (⟨a,c,i,j,k⟩ : (A.product B m).I d) ≠ ⟨a',c',i',j',k'⟩ := by
      intro he
      exact ha (congrArg Sigma.fst he)
    rw [ite_eq_right hn,P.disjoint C a a' ha,zero_kronecker,Matrix.zero_mul,Matrix.mul_zero]

theorem product_complete :
    (∑ d, ∑ i, inT D P Q d i * outT D P Q d i) = 1 := by
  simp only [inT,outT,Copies.product,Fintype.sum_sigma,Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ c, ∑ i, ∑ j, (P.u a i * P.p a i) ⊗ₖ (Q.u c j * Q.p c j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mul_assoc (_ ⊗ₖ _),← Matrix.mul_assoc (col D a c _ _),← Matrix.mul_sum,
        ← Matrix.sum_mul,cr,Matrix.one_mul,mul_kronecker_mul]
    _ = _ := by
      conv_lhs =>
        enter [2,a]
        rw [Finset.sum_comm]
      simp only [← kronecker_sum_right,Q.complete,← kronecker_sum_left,P.complete,one_kronecker_one]

def graft (C : Family L) : Frame (A.product B m) L (tensor b hb X Y) where
  u := inT D P Q
  p := outT D P Q
  hu d i := Maps.comp (Maps.tensor b hb (P.hu _ _) (Q.hu _ _)) ((D _ _).hu _ _)
  hp d i := Maps.comp ((D _ _).hp _ _) (Maps.tensor b hb (P.hp _ _) (Q.hp _ _))
  dual := product_dual C D P Q
  complete := product_complete D P Q

end LeanK6.Tree.Frame
