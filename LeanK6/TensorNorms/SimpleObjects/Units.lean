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

/-! # Matrix units on all morphism spaces in a split central category -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Decomp
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x}
    {X Y Z : Letter.{0} t x} (P : Decomp L X) (Q : Decomp L Y)

abbrev Index := Σ a, Fin (Q.n a) × Fin (P.n a)

def matrixUnit (i : P.Index Q) : Maps X Y :=
  ⟨Q.u i.1 i.2.1 * P.p i.1 i.2.2,Maps.comp (Q.hu _ _) (P.hp _ _)⟩

def entry (f : Maps X Y) (a : S) (i : Fin (Q.n a)) (j : Fin (P.n a)) :=
  Q.p a i * f.val * P.u a j

variable (H : Family L)

def point (a : S) : (L a).V := Classical.choice (H.pos a)

def coefficients : Maps X Y →ₗ[K] (P.Index Q → K) where
  toFun f l := P.entry Q f l.1 l.2.1 l.2.2 (point H l.1) (point H l.1)
  map_add' f g := by
    ext ⟨a,i,j⟩
    simp only [entry,Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' r f := by
    ext ⟨a,i,j⟩
    simp only [entry,Submodule.coe_smul_of_tower,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

theorem scalar (f : Maps X Y) (a : S) (i : Fin (Q.n a)) (j : Fin (P.n a)) :
    P.entry Q f a i j = P.coefficients Q H f ⟨a,i,j⟩ • 1 := by
  have hm : P.entry Q f a i j ∈ Maps (L a) (L a) :=
    Maps.comp (Maps.comp (Q.hp a i) f.property) (P.hu a j)
  obtain ⟨z,hz⟩ := H.schur a _ hm
  change _ = P.entry Q f a i j (point H a) (point H a) • 1
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]

theorem value (i j : P.Index Q) :
    P.coefficients Q H (P.matrixUnit Q i) j = if j = i then 1 else 0 := by
  obtain ⟨a,r,s⟩ := i
  obtain ⟨b,u,v⟩ := j
  change (Q.p b u * (Q.u a r * P.p a s) * P.u b v) (point H b) (point H b) = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (P.p a s)]
  by_cases h : b = a
  · subst b
    rw [Q.dual,P.dual]
    by_cases hu : u = r
    · subst u
      by_cases hv : v = s
      · subst v
        simp
      · simp [hv,Ne.symm hv]
    · simp [hu]
  · have hn : (⟨b,u,v⟩ : P.Index Q) ≠ ⟨a,r,s⟩ := fun he => h (congrArg Sigma.fst he)
    rw [Q.disjoint H b a h,Matrix.zero_mul,Matrix.zero_apply,ite_eq_right hn]

theorem row_expand (f : Maps X Y) (a : S) (i : Fin (Q.n a)) :
    Q.p a i * f.val = ∑ j, P.coefficients Q H f ⟨a,i,j⟩ • P.p a j := by
  calc
    _ = Q.p a i * f.val * (∑ b, ∑ j, P.u b j * P.p b j) := by rw [P.complete,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum,Finset.sum_eq_single a]
      · rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mul_assoc]
        exact (congrArg (· * P.p a j) (P.scalar Q H f a i j)).trans (by
          rw [Matrix.smul_mul,Matrix.one_mul])
      · intro b _ hb
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have he := H.off b a hb _
          (Maps.comp (Maps.comp (Q.hp a i) f.property) (P.hu b j))
        rw [← Matrix.mul_assoc,he,Matrix.zero_mul]
      · simp

theorem expand (f : Maps X Y) :
    (∑ i, P.coefficients Q H f i • P.matrixUnit Q i) = f := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,matrixUnit,
    Fintype.sum_sigma,Fintype.sum_prod_type]
  conv_rhs => rw [← Matrix.one_mul f.val,← Q.complete,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,P.row_expand Q H,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Matrix.mul_smul _ _ _).symm

def equiv : Maps X Y ≃ₗ[K] (P.Index Q → K) where
  toLinearMap := P.coefficients Q H
  invFun c := ∑ i, c i • P.matrixUnit Q i
  left_inv := P.expand Q H
  right_inv := by
    intro c
    ext i
    simp [map_sum,Pi.smul_apply,P.value Q H]

def basis := Basis.ofEquivFun (P.equiv Q H)

theorem basis_repr (f : Maps X Y) (i : P.Index Q) :
    (P.basis Q H).repr f i = P.coefficients Q H f i := by
  rw [basis,Basis.ofEquivFun_repr_apply]
  rfl

theorem basis_apply (i : P.Index Q) : P.basis Q H i = P.matrixUnit Q i := by
  apply (P.basis Q H).repr.injective
  ext j
  rw [Basis.repr_self_apply,P.basis_repr,P.value]
  simp [eq_comm]

end LeanK6.Simple.Decomp
