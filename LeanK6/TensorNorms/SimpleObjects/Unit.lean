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

public import LeanK6.TensorNorms.SimpleObjects.Family

/-! # Taking the tensor unit itself as the simple representative -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] {L : S → Letter.{0} t x} {X : Letter.{0} t x}

theorem Decomp.exists_position (Q : Decomp L X) [Nonempty X.V] :
    ∃ a, Nonempty (Fin (Q.n a)) := by
  by_contra! h
  have he : (0 : Matrix X.V X.V K) = 1 := by
    refine Eq.trans ?_ Q.complete
    symm
    exact Finset.sum_eq_zero fun a _ => by
      letI : IsEmpty (Fin (Q.n a)) := h a
      simp
  obtain ⟨i⟩ := (inferInstance : Nonempty X.V)
  simpa using congrArg (fun M => M i i) he

theorem Decomp.isomorphic (Q : Decomp L X) (H : Family L) [Nonempty X.V]
    (hX : ∀ f, f ∈ Maps X X → ∃ z : K, f = z • 1) :
    ∃ a, Nonempty (Iso (L a) X) := by
  obtain ⟨a,⟨i⟩⟩ := Q.exists_position
  have hi : Q.p a i * Q.u a i = 1 := by rw [Q.dual,ite_eq_left rfl]
  refine ⟨a,⟨⟨Q.u a i,Q.p a i,Q.hu _ _,Q.hp _ _,?_,hi⟩⟩⟩
  obtain ⟨z,hz⟩ := hX _ (Maps.comp (Q.hu _ _) (Q.hp _ _))
  have he : (1 : Matrix (L a).V (L a).V K) = z • 1 := by
    calc
      _ = Q.p a i * (Q.u a i * Q.p a i) * Q.u a i := by
        rw [← Matrix.mul_assoc,hi,Matrix.one_mul,hi]
      _ = _ := by rw [hz,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hi]
  obtain ⟨v⟩ := H.pos a
  have hz1 := congrArg (fun M => M v v) he
  simp only [Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,mul_one] at hz1
  rw [hz,← hz1,one_smul]

theorem Family.replace [DecidableEq S] (H : Family L) (a : S) (q : Iso (L a) X) :
    ∃ R : S → Letter.{0} t x, Family R ∧ R a = X := by
  let R := fun i => if i = a then X else L i
  have e (i : S) : Nonempty (Iso (L i) (R i)) := by
    by_cases h : i = a
    · subst i
      simpa only [R,ite_true] using (show Nonempty (Iso (L a) X) from ⟨q⟩)
    · simpa only [R,ite_eq_right h] using (show Nonempty (Iso (L i) (L i)) from ⟨Iso.refl _⟩)
  exact ⟨R,H.move (fun i => Classical.choice (e i)),ite_eq_left rfl⟩

theorem Family.unit [DecidableEq S] (H : Family L) (X : Letter.{0} t x)
    [Unique X.V] :
    ∃ (R : S → Letter.{0} t x) (a : S), Family R ∧ R a = X := by
  have hX (f : Matrix X.V X.V K) (_ : f ∈ Maps X X) :
      ∃ z : K, f = z • 1 := by
    refine ⟨f default default,?_⟩
    ext i j
    rw [Unique.eq_default i,Unique.eq_default j,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one]
  obtain ⟨Q⟩ := H.split X
  obtain ⟨a,⟨q⟩⟩ := Q.isomorphic H hX
  obtain ⟨R,hR,e⟩ := H.replace a q
  exact ⟨R,a,hR,e⟩

end LeanK6.Simple
