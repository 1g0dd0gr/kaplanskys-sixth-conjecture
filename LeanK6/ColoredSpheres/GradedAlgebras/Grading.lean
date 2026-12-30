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

public import LeanK6.ColoredSpheres.AlgebraObjects
public import LeanK6.ColoredSpheres.DiskGroups.Presentation
public import LeanK6.ColoredSpheres.DiskGroups.Components
public import LeanK6.ColoredSpheres.RibbonOperators.Generator
public import LeanK6.ColoredSpheres.RibbonOperators.Eigen
public import LeanK6.ColoredSpheres.RelativeHomology.Spanned

@[expose] public section
noncomputable section
namespace Divisibility.InvariantHomology

open Module LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.PeriodMaps.Selection
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.Statements
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {B : Type*} [Ring B] [Algebra k B] {ρ : J →ₐ[k] End k B} {W : Submodule k B}
  {δ : B →ₐ[k] B}

theorem powers_graded (G : Tails.Generated ρ δ W) :
    Nonempty (GradedAlgebra (fun n : ℕ => W ^ n)) ∧ Algebra.adjoin k (W : Set B) = ⊤ := by
  have independent : iSupIndep (fun n : ℕ => W ^ n) :=
    ((Module.End.eigenspaces_iSupIndep δ.toLinearMap).comp Tails.power_injective).mono
      fun n x hx => Module.End.mem_eigenspace_iff.mpr (G.power n x hx)
  have dec : DirectSum.IsInternal (fun n : ℕ => W ^ n) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨independent,G.total⟩
  let := DirectSum.IsInternal.chooseDecomposition _ dec
  refine ⟨⟨GradedRing.mk⟩,?_⟩
  let R := Algebra.adjoin k (W : Set B)
  have incl : W ≤ R.toSubmodule := fun _ hx => Algebra.subset_adjoin hx
  have contains (n : ℕ) : W ^ n ≤ R.toSubmodule := by
    induction n with
    | zero => rw [pow_zero]; exact Submodule.one_le.mpr R.one_mem
    | succ n ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => R.mul_mem (ih hx) (incl hy)
  have all : (⊤ : Submodule k B) ≤ R.toSubmodule := G.total.ge.trans (iSup_le contains)
  exact top_unique fun x _ => all (show x ∈ (⊤ : Submodule k B) from trivial)

theorem generated_iff_graded :
    (∃ δ : B →ₐ[k] B, Tails.Generated ρ δ W) ↔
      MultActionCompat ρ ∧ Channel.UnitAction ρ ∧
      ∃ 𝓑 : ℕ → Submodule k B, Nonempty (GradedAlgebra 𝓑) ∧
        𝓑 0 = 1 ∧ 𝓑 1 = W ∧ (∀ n, Tails.Stable ρ (𝓑 n)) ∧
        (𝓑 1).FG ∧ Algebra.adjoin k (𝓑 1 : Set B) = ⊤ := by
  constructor
  · rintro ⟨δ,G⟩
    obtain ⟨g,h⟩ := powers_graded G
    exact ⟨G.compat,G.unit,fun n => W ^ n,g,pow_zero W,pow_one W,
      G.pow,by simpa using G.fg,by simpa using h⟩
  · rintro ⟨hm,hu,𝓑,⟨graded⟩,_,hW,hs,hf,hg⟩
    obtain ⟨δ,_,gen⟩ := generated_of_grading ρ hm hu 𝓑 hs hf hg
    exact ⟨δ,hW ▸ gen⟩

variable {I : Type*} [Fintype I] [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

def totalPart (n : ℕ) : Submodule k (DiskAlg C T) :=
  ⨆ a : {α : I → ℕ // ∑ i, α i = n}, fiber (letters C T) a.1

theorem totalPart_eq (n : ℕ) : totalPart C T n = atoms C T ^ n := by
  have G := disk_generated C T
  have sub (m : ℕ) : totalPart C T m ≤ atoms C T ^ m := by
    apply iSup_le
    rintro ⟨α,hα⟩
    exact hα ▸ DiskModel.component_bound C T α
  have total : (⨆ m, totalPart C T m) = ⊤ := by
    apply eq_top_iff.mpr
    have cover := spanned_letters C T
    unfold Spanned at cover
    rw [← cover]
    apply Submodule.span_le.mpr
    rintro x ⟨α,hα⟩
    refine (le_iSup (totalPart C T) (∑ i, α i)) ?_
    exact (le_iSup (fun a : {β : I → ℕ // ∑ i, β i = ∑ i, α i} =>
      fiber (letters C T) a.1) ⟨α,rfl⟩) hα
  refine le_antisymm (sub n) fun x hx => ?_
  exact Tails.recover (totalPart C T) (fun m y hy => G.power m y (sub m hy))
    (by rw [total]; exact Submodule.mem_top) (G.power n x hx)

theorem disk_grading :
    Nonempty (GradedAlgebra (totalPart C T)) ∧
      totalPart C T 0 = 1 ∧ totalPart C T 1 = atoms C T ∧
      (∀ n, Tails.Stable (diskAct C T) (totalPart C T n)) ∧
      (totalPart C T 1).FG ∧ Algebra.adjoin k (totalPart C T 1 : Set (DiskAlg C T)) = ⊤ := by
  have G := disk_generated C T
  have g := (powers_graded G).1
  have h := DiskModel.generated C T
  rw [show totalPart C T = fun n => atoms C T ^ n from funext (totalPart_eq C T)]
  exact ⟨g,pow_zero _,pow_one _,G.pow,by simpa using G.fg,by simpa using h⟩

end Divisibility.InvariantHomology
end
