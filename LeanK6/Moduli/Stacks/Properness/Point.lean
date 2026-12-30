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

public import LeanK6.Moduli.Stacks.Properness.Criterion
public import LeanK6.Moduli.Stacks.Properness.Limited

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic.UltrapowerBounds
open Filter MvPolynomial

variable {α : Type} (u : Ultrafilter α) {σ : Type} {X Y : Affine}

def coordinates (x : α → σ → ℂ) (j : σ) : Power u ℂ := proj u (fun i => x i j)

theorem evaluation (x : α → σ → ℂ) (p : MvPolynomial σ ℂ) :
    aeval (coordinates u x) p = proj u (fun i => aeval (x i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,Algebra.algebraMap_self_apply,proj_const]
  | add p q hp hq =>
    rw [map_add,hp,hq,← map_add]
    exact congrArg (proj u) (funext fun i => (map_add (aeval (x i)) p q).symm)
  | mul_X p j hp =>
    rw [map_mul,hp,aeval_X,coordinates,← map_mul]
    apply congrArg (proj u)
    funext i
    rw [Pi.mul_apply,map_mul,aeval_X]

theorem in_locus (x : α → X.I → ℂ) :
    coordinates u x ∈ X.locus (Power u ℂ) ↔ ∀ᶠ i in (u : Filter α), x i ∈ X.locus ℂ := by
  change (∀ j, aeval (coordinates u x) (X.eqn j) = 0) ↔
    ∀ᶠ i in (u : Filter α), ∀ j, aeval (x i) (X.eqn j) = 0
  rw [eventually_all]
  exact forall_congr' fun j => by rw [evaluation,proj_zero]

def point (x : α → X.C) : X.Pt (Power u ℂ) :=
  ⟨coordinates u (fun i => (x i).val),
    (in_locus u _).mpr (Eventually.of_forall fun i => (x i).property)⟩

theorem point_eq {x y : α → X.C} :
    point u x = point u y ↔ ∀ᶠ i in (u : Filter α), x i = y i := by
  simp only [Subtype.ext_iff,funext_iff,point,coordinates,proj_eq,EventuallyEq]
  exact eventually_all.symm

theorem points_onto : Function.Surjective (point (X := X) u) := by
  classical
  intro y
  choose f hf using fun j => onto u (y.val j)
  let z := fun i : α => fun j => f j i
  have e : coordinates u z = y.val := funext hf
  have h : ∀ᶠ i in (u : Filter α), z i ∈ X.locus ℂ := (in_locus u z).mp (e.symm ▸ y.property)
  obtain ⟨a,ha⟩ := h.exists
  let x : α → X.C := fun i => if hi : z i ∈ X.locus ℂ then ⟨z i,hi⟩ else ⟨z a,ha⟩
  refine ⟨x,Subtype.ext (Eq.trans ?_ e)⟩
  funext j
  apply (proj_eq u).mpr
  exact h.mono fun i hi => by simp only [x,dite_eq_left hi]

theorem map_point (f : Regular X Y) (x : α → X.C) :
    f.app (point u x) = point u (fun i => f.map (x i)) :=
  Subtype.ext (funext fun j => evaluation u (fun i => (x i).val) (f.pol j))

theorem bound {x : α → X.C} (h : ∀ j, (point u x).val j ∈ integers u) :
    ∃ r : ℝ, ∀ᶠ i in (u : Filter α), ‖(x i).val‖ ≤ r := by
  choose r hr he using fun j => (bounded u (fun i => (x i).val j)).mp (h j)
  have hi : ∀ᶠ i in (u : Filter α), ∀ j, ‖(x i).val j‖ ≤ r j := eventually_all.mpr he
  have h₀ : ∀ i ∈ Finset.univ, 0 ≤ r i := fun i _ => hr i
  refine ⟨∑ j, r j, hi.mono fun i e => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg h₀)).mpr ?_⟩
  exact fun j => (e j).trans (Finset.single_le_sum h₀ (Finset.mem_univ j))

end LeanK6.Divisibility.Algebraic.UltrapowerBounds
end
