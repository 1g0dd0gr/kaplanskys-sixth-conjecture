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

public import LeanK6.InvariantTensors.FusionRules.Trivalent

/-! # Resolving the regular object after bending one trivalent leg -/
@[expose] public section
noncomputable section
namespace LeanK6.Fusion.Trivalent
open LeanK6.Rigidity Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] {F : Rules S} {V : S → Type}
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [Field k] (T : Trivalent F V k)

abbrev Bent (F : Rules S) (V : S → Type) (b f : S) :=
  Σ c, Fin (F.n (b,c,f)) × V c

def bent (b f : S) : Matrix (V b × V f) (Bent F V b f) k :=
  Matrix.of fun p q => T.u b q.1 f q.2.1 (p.1,q.2.2) p.2

def bentDual (b f : S) : Matrix (Bent F V b f) (V b × V f) k :=
  Matrix.of fun p q => (F.d p.1 : k) / F.d f * T.p b p.1 f p.2.1 q.2 (q.1,p.2.2)

theorem bentEntry (b f c d : S) (i : Fin (F.n (b,c,f))) (j : Fin (F.n (b,d,f)))
    (r : V c) (s : V d) :
    (T.bentDual b f * T.bent b f) ⟨c,i,r⟩ ⟨d,j,s⟩ =
      (F.d c : k) / F.d f * first (T.u b d f j * T.p b c f i) s r := by
  simp only [bent,bentDual,Matrix.mul_apply,of_apply,Fintype.sum_prod_type,first,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [mul_assoc,mul_comm (T.p b c f i w (v,r))]

variable [CharZero k]

theorem bentDual_bent (b f : S) : T.bentDual b f * T.bent b f = 1 := by
  ext ⟨c,i,r⟩ ⟨d,j,s⟩
  rw [bentEntry]
  by_cases h : c = d
  · subst d
    rw [T.left_trace]
    have hc : (F.d c : k) ≠ 0 := Nat.cast_ne_zero.mpr (F.pos c).ne'
    have hf : (F.d f : k) ≠ 0 := Nat.cast_ne_zero.mpr (F.pos f).ne'
    by_cases hi : j = i
    · subst j
      by_cases hr : s = r
      · subst s
        simp only [ite_true,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_one]
        field_simp
      · have hn : (⟨c,i,r⟩ : Bent F V b f) ≠ ⟨c,i,s⟩ := by simp [Ne.symm hr]
        simp [hr,hn]
    · have hn : (⟨c,i,r⟩ : Bent F V b f) ≠ ⟨c,j,s⟩ := by simp [Ne.symm hi]
      rw [Matrix.one_apply,ite_eq_right hn,ite_eq_right hi,zero_smul,Matrix.zero_apply,mul_zero]
  · have hn : (⟨c,i,r⟩ : Bent F V b f) ≠ ⟨d,j,s⟩ :=
      fun e => h (congrArg Sigma.fst e)
    rw [T.lzero _ _ _ _ (Ne.symm h),Matrix.zero_apply,mul_zero,Matrix.one_apply,ite_eq_right hn]

theorem bent_bentDual (b f : S) : T.bent b f * T.bentDual b f = 1 := by
  have he : Fintype.card (V b × V f) = Fintype.card (Bent F V b f) := by
    simp only [Bent,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,T.card,F.dual]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ k he).mpr (T.bentDual_bent b f)

/-- Orthogonality in the opposite channel, including all multiplicity
indices. This is the identity used when summing over the last simple. -/
theorem regular (b f : S) (v w : V b) (i j : V f) :
    (∑ c, (F.d c : k) * ∑ l, ∑ t,
      T.u b c f l (v,t) i * T.p b c f l j (w,t)) =
      (F.d f : k) * ((1 : Matrix (V b) (V b) k) v w *
        (1 : Matrix (V f) (V f) k) i j) := by
  have hf : (F.d f : k) ≠ 0 := Nat.cast_ne_zero.mpr (F.pos f).ne'
  have he' : (T.bent b f * T.bentDual b f) (v,i) (w,j) =
      ((1 : Matrix (V b) (V b) k) v w * (1 : Matrix (V f) (V f) k) i j) := by
    rw [T.bent_bentDual]
    exact congrArg (fun M : Matrix (V b × V f) (V b × V f) k => M (v,i) (w,j))
      Matrix.one_kronecker_one.symm
  rw [← he']
  simp only [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_prod_type,bent,bentDual,
    of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun t _ => ?_
  field_simp

end LeanK6.Fusion.Trivalent
