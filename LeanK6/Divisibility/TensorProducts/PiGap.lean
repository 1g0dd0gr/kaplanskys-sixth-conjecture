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

public import LeanK6.TensorNorms.Filtrations.PairingGap
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.Orthogonal
open Module
variable {K I : Type*} [Field K] [Fintype I] {w : AddValuation K (WithTop ℝ)}
variable {X Y : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]

def fieldInf (a : I → WithTop ℝ) : WithTop ℝ := Finset.univ.inf a

@[simp] theorem le_fieldInf_iff {a : I → WithTop ℝ} {b : WithTop ℝ} :
    b ≤ fieldInf a ↔ ∀ i, b ≤ a i := by simp [fieldInf]

theorem fieldInf_le (a : I → WithTop ℝ) (i : I) : fieldInf a ≤ a i :=
  le_fieldInf_iff.mp le_rfl i

theorem fieldInf_translate (a : I → WithTop ℝ) (c : WithTop ℝ) :
    fieldInf (fun i => c + a i) = c + fieldInf a := by
  classical
  rcases isEmpty_or_nonempty I with h | h
  · simp [fieldInf]
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset I)
      Finset.univ_nonempty a
    change fieldInf a = a i at hi
    exact le_antisymm ((fieldInf_le _ i).trans_eq (congrArg (c + ·) hi.symm))
      (le_fieldInf_iff.mpr (fun j => add_le_add_right (fieldInf_le a j) _))

def piInf (s : ∀ i, X i → WithTop ℝ) (x : ∀ i, X i) : WithTop ℝ :=
  fieldInf (fun i => s i (x i))

theorem IsNorm.ofPiInf {s : ∀ i, X i → WithTop ℝ} (h : ∀ i, IsNorm w (s i)) :
    IsNorm w (piInf s) where
  top x := by
    constructor
    · intro hx
      funext i
      exact (h i).top _ |>.mp (top_le_iff.mp (hx ▸ fieldInf_le (fun i => s i (x i)) i))
    · intro hx
      subst x
      apply top_le_iff.mp
      exact le_fieldInf_iff.mpr (fun i => by rw [Pi.zero_apply,(h i).zero])
  smul a x := by
    simp only [piInf,Pi.smul_apply,fun i z => (h i).smul a z,fieldInf_translate]
  add x y := by
    apply le_fieldInf_iff.mpr
    intro i
    exact (min_le_min (fieldInf_le _ i) (fieldInf_le _ i)).trans ((h i).add _ _)

variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

theorem IsNorm.piInf_congr {s : ∀ i, X i → WithTop ℝ} (h : ∀ i, IsNorm w (s i))
    (e : V ≃ₗ[K] (∀ i, X i)) : IsNorm w (piInf s ∘ e) :=
  (IsNorm.ofPiInf h).pullback e.toLinearMap e.injective

theorem piInf_single [DecidableEq I] {s : ∀ i, X i → WithTop ℝ}
    (h : ∀ i, IsNorm w (s i)) (i : I) (x : X i) : piInf s (Pi.single i x) = s i x := by
  apply le_antisymm
  · simpa [piInf] using fieldInf_le (fun j => s j (Pi.single i x j)) i
  · apply le_fieldInf_iff.mpr
    intro j
    by_cases eq : j = i
    · subst j
      simp
    · rw [Pi.single_eq_of_ne eq,(h j).zero]
      exact le_top

variable [FiniteDimensional K V] [∀ i, FiniteDimensional K (X i)]

theorem dual_piInf_congr {s : ∀ i, X i → WithTop ℝ} (h : ∀ i, IsNorm w (s i))
    (e : V ≃ₗ[K] (∀ i, X i)) (B : ScalarBalls w) (hw : Function.Surjective w)
    (f : Dual K V) (g : ∀ i, Dual K (X i)) (he : ∀ z, f z = ∑ i, g i (e z i)) :
    dual w (piInf s ∘ e) f = fieldInf (fun i => dual w (s i) (g i)) := by
  classical
  let H := IsNorm.piInf_congr h e
  apply le_antisymm
  · apply le_fieldInf_iff.mpr
    intro i
    apply ((h i).dual_iff B hw _ _).mpr
    intro x
    have hx := H.dual_le B hw f (e.symm (Pi.single i x))
    rw [he,e.apply_symm_apply] at hx
    change dual w (piInf s ∘ e) f + piInf s (e (e.symm (Pi.single i x))) ≤ _ at hx
    rw [e.apply_symm_apply,piInf_single h] at hx
    have eq : (∑ j, g j (Pi.single i x j)) = g i x := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj,map_zero]
      · simp
    rwa [eq] at hx
  · apply (H.dual_iff B hw f _).mpr
    intro z
    rw [he]
    apply value_sum
    intro i _
    exact (add_le_add (fieldInf_le _ i) (fieldInf_le _ i)).trans ((h i).dual_le B hw _ _)

theorem PairingGap.piInf_congr
    {s : ∀ i, X i → WithTop ℝ} {t : ∀ i, Y i → WithTop ℝ}
    (hs : ∀ i, IsNorm w (s i)) (r : V ≃ₗ[K] (∀ i, X i)) (q : U ≃ₗ[K] (∀ i, Y i))
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (e : U ≃ₗ[K] Dual K V) (e' : ∀ i, Y i ≃ₗ[K] Dual K (X i))
    (he : ∀ u v, e u v = ∑ i, e' i (q u i) (r v i))
    {C : WithTop ℝ} (g : ∀ i, PairingGap w (s i) (t i) (e' i) C) :
    PairingGap w (piInf s ∘ r) (piInf t ∘ q) e C := by
  constructor
  · intro u
    rw [dual_piInf_congr hs r B hw (e u) _ (he u)]
    exact le_fieldInf_iff.mpr (fun i => (fieldInf_le _ i).trans ((g i).lower _))
  · intro u
    rw [dual_piInf_congr hs r B hw (e u) _ (he u)]
    change fieldInf _ ≤ C + fieldInf (fun i => t i (q u i))
    rw [← fieldInf_translate]
    exact le_fieldInf_iff.mpr (fun i => (fieldInf_le _ i).trans ((g i).upper _))


end LeanK6.Orthogonal
