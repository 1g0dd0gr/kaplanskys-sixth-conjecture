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
public import LeanK6.Divisibility.ProductCategories.RepUniversalMatrix

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

open LeanK6.Statements.Fusion
variable {k : Type} [Field k] [Linear k C] {S : Type} [Fintype S] (A : Simples k C S)

theorem simpleSection {X : C} (j : S) (f : X ⟶ A.obj j) (hf : f ≠ 0) :
    ∃ s : A.obj j ⟶ X, s ≫ f = 𝟙 _ := by
  obtain ⟨m, e, q, h⟩ := A.split X
  have hne : ∃ i a, e i a ≫ f ≠ 0 := by
    by_contra! hh
    apply hf
    calc
      f = (∑ i, ∑ a, q i a ≫ e i a) ≫ f := by rw [h, Category.id_comp]
      _ = 0 := by simp only [sum_comp, Category.assoc, hh, comp_zero, Finset.sum_const_zero]
  obtain ⟨i, a, ha⟩ := hne
  have hij : i = j := by
    by_contra h
    exact ha (A.distinct i j h _)
  subst i
  obtain ⟨c, hc⟩ := A.scalar j (e j a ≫ f)
  have h0 : c ≠ 0 := by
    intro h
    exact ha (hc.trans (by rw [h, zero_smul]))
  exact ⟨c⁻¹ • e j a, by rw [Linear.smul_comp, hc, inv_smul_smul₀ h0]⟩

def HasSplitImage {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ Y) (u : Z ⟶ X) (v : Y ⟶ Z),
    a ≫ b = f ∧ u ≫ a = 𝟙 Z ∧ b ≫ v = 𝟙 Z

variable [HasFiniteBiproducts C]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem splitImageStep {X Y J : C} (f : X ⟶ Y) (q : Y ⟶ J)
    (s : J ⟶ X) (hs : s ≫ f ≫ q = 𝟙 J)
    (h : HasSplitImage ((𝟙 X - (f ≫ q) ≫ s) ≫ f)) : HasSplitImage f := by
  obtain ⟨Z, a, b, u, v, hab, hua, hbv⟩ := h
  let z := f ≫ q
  let w := s ≫ f
  have hsz : s ≫ z = 𝟙 J := hs
  have hwq : w ≫ q = 𝟙 J := (Category.assoc _ _ _).trans hs
  have hsa : s ≫ a = 0 := by
    have H : (s ≫ a) ≫ b = 0 := by
      rw [Category.assoc, hab, ← Category.assoc, comp_sub, Category.comp_id,
        ← Category.assoc s (f ≫ q) s, hs, Category.id_comp, sub_self, zero_comp]
    rw [← Category.comp_id (s ≫ a), ← hbv, ← Category.assoc, H, zero_comp]
  have hbq : b ≫ q = 0 := by
    have H : a ≫ b ≫ q = 0 := by
      rw [← Category.assoc, hab, Category.assoc, sub_comp, Category.id_comp,
        Category.assoc (f ≫ q) s (f ≫ q), hs, Category.comp_id, sub_self]
    rw [← Category.id_comp (b ≫ q), ← hua, Category.assoc, H, comp_zero]
  let u' := u ≫ (𝟙 X - z ≫ s)
  let v' := (𝟙 Y - q ≫ w) ≫ v
  have hu'z : u' ≫ z = 0 := by
    dsimp only [u']
    rw [Category.assoc, sub_comp, Category.id_comp, Category.assoc,
      hsz, Category.comp_id, sub_self, comp_zero]
  have hu'a : u' ≫ a = 𝟙 Z := by
    dsimp only [u']
    rw [Category.assoc, sub_comp, Category.id_comp, Category.assoc, hsa, comp_zero, sub_zero, hua]
  have hwv' : w ≫ v' = 0 := by
    dsimp only [v']
    rw [← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc,
      hwq, Category.id_comp, sub_self, zero_comp]
  have hbv' : b ≫ v' = 𝟙 Z := by
    dsimp only [v']
    rw [← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc,
      hbq, zero_comp, sub_zero, hbv]
  refine ⟨J ⊞ Z, biprod.lift z a, biprod.desc w b, biprod.desc s u', biprod.lift q v',
    ?_, ?_, ?_⟩
  · rw [biprod.lift_desc, hab, sub_comp, Category.id_comp, Category.assoc (f ≫ q) s f]
    exact add_sub_cancel _ _
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [hsz, hsa, hu'z, hu'a]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [hwq, hbq, hwv', hbv']

open scoped ZeroObject in
theorem splitImageFinset {X Y : C} {I : Type} (σ : I → S)
    (q : ∀ i, Y ⟶ A.obj (σ i)) (e : ∀ i, A.obj (σ i) ⟶ Y) (t : Finset I)
    (f : X ⟶ Y) (h : (∑ i ∈ t, f ≫ q i ≫ e i) = f) : HasSplitImage f := by
  classical
  induction t using Finset.strongInductionOn generalizing f with
  | _ t ih =>
    by_cases hf : f = 0
    · exact ⟨0, 0, 0, 0, 0, by simp [hf]⟩
    have hne : ∃ j ∈ t, f ≫ q j ≠ 0 := by
      by_contra! hh
      apply hf
      exact h.symm.trans (Finset.sum_eq_zero (fun i hi => by
        rw [← Category.assoc, hh i hi, zero_comp]))
    obtain ⟨j, hj, hj'⟩ := hne
    obtain ⟨s, hs⟩ := simpleSection A (σ j) _ hj'
    apply splitImageStep f (q j) s hs
    apply ih (t.erase j) (Finset.erase_ssubset hj)
    let p := 𝟙 X - (f ≫ q j) ≫ s
    have hp : (p ≫ f) ≫ q j = 0 := by
      dsimp only [p]
      rw [Category.assoc, sub_comp, Category.id_comp,
        Category.assoc (f ≫ q j) s (f ≫ q j), hs, Category.comp_id, sub_self]
    have ht : (∑ i ∈ t, (p ≫ f) ≫ q i ≫ e i) = p ≫ f := by
      simp only [Category.assoc, ← comp_sum, h]
    rw [← Finset.add_sum_erase _ _ hj, ← Category.assoc (p ≫ f), hp, zero_comp, zero_add] at ht
    exact ht

include A in
theorem splitImage {X Y : C} (f : X ⟶ Y) : HasSplitImage f := by
  obtain ⟨m, e, q, h⟩ := A.split Y
  refine splitImageFinset A (fun i : Σ j, Fin (m j) => i.1)
    (fun i => q i.1 i.2) (fun i => e i.1 i.2) Finset.univ f ?_
  rw [Fintype.sum_sigma]
  simp only [← comp_sum, h, Category.comp_id]

include A in
theorem splitIdempotent {Y : C} (p : Y ⟶ Y) (hp : p ≫ p = p) :
    ∃ (Q : C) (a : Y ⟶ Q) (b : Q ⟶ Y), a ≫ b = p ∧ b ≫ a = 𝟙 Q := by
  obtain ⟨Q, a, b, u, v, hab, hua, hbv⟩ := splitImage A p
  refine ⟨Q, a, b, hab, ?_⟩
  rw [← hab] at hp
  have h := congrArg (fun z => u ≫ z ≫ v) hp
  simp only [Category.assoc, hbv, Category.comp_id] at h
  rw [← Category.assoc u a, hua, Category.id_comp] at h
  exact h

structure SplitCokernel {X Y : C} (f : X ⟶ Y) where
  Q : C
  π : Y ⟶ Q
  s : Q ⟶ Y
  t : Y ⟶ X
  condition : f ≫ π = 0
  section_π : s ≫ π = 𝟙 Q
  projection : π ≫ s = 𝟙 Y - t ≫ f

include A in
theorem splitCokernel {X Y : C} (f : X ⟶ Y) : Nonempty (SplitCokernel f) := by
  obtain ⟨Z, a, b, u, v, hab, hua, hbv⟩ := splitImage A f
  let t := v ≫ u
  have htf : t ≫ f = v ≫ b := by
    dsimp only [t]
    rw [← hab, Category.assoc, ← Category.assoc u, hua, Category.id_comp]
  have hftf : f ≫ t ≫ f = f := by
    rw [htf, ← hab, Category.assoc, ← Category.assoc b, hbv, Category.id_comp]
  let p := 𝟙 Y - t ≫ f
  have hfp : f ≫ p = 0 := by
    dsimp only [p]
    rw [comp_sub, Category.comp_id, hftf, sub_self]
  have hp : p ≫ p = p :=
    calc
      _ = p - t ≫ f ≫ p := by
        change (𝟙 Y - t ≫ f) ≫ p = _
        rw [sub_comp, Category.id_comp, Category.assoc]
      _ = p := by rw [hfp, comp_zero, sub_zero]
  obtain ⟨Q, q, s, hqs, hsq⟩ := splitIdempotent A p hp
  refine ⟨⟨Q, q, s, t, ?_, hsq, hqs⟩⟩
  rw [← Category.comp_id (f ≫ q), ← hsq, ← Category.assoc, Category.assoc f q s,
    hqs, hfp, zero_comp]

end LeanK6.Divisibility.ProductCenter.Universal
end
