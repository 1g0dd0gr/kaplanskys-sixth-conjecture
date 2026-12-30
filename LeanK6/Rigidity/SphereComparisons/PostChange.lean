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

public import LeanK6.Rigidity.SphereComparisons.ColumnBasis
public import LeanK6.Rigidity.SphereComparisons.Post
public import LeanK6.Rigidity.SphereComparisons.WordChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4800

/-! §5.1. The same simple multiplicity matrix over the algebraic numbers
gives the complex matrix and the local matrix entry by entry. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

variable {k K J J' : Type*} [Field k] [Field K] [Ring J] [Ring J']
  [HopfAlgebra k J] [HopfAlgebra K J']
  {n : ℕ} {d : Fin n → ℕ}
  {σ : k →+* K} {e : J ≃ₐ[k] SplitAlg k d} {e' : J' ≃ₐ[K] SplitAlg K d}
  {T : Crossing k J} {T' : Crossing K J'}
  (D : WordChange σ e e' T T')

theorem coordinate_map_on_basis (i : Fin n) (j : Fin (d i)) :
    D.f (RibbonOperators.coord e i j (Pi.single j 1)) = RibbonOperators.coord e' i j (Pi.single j 1) := by
  apply e'.injective
  funext l a b
  rw [D.coord, coord_apply, coord_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  by_cases h : l = i
  · subst l
    by_cases hb : b = j <;> by_cases ha : a = j <;>
      simp [Matrix.vecMulVec_apply, Pi.single_apply, ha, hb]
  · simp [Pi.single_eq_of_ne h]

include D in
theorem projector_map (i : Fin n) (j : Fin (d i)) (w : List (Fin n))
    (x : (word e w).X) :
    wordLift σ e e' w (evaluateIntertwiner e i (word e w).act j
      (intertwinerColumn e i (word e w).act j x)) =
      evaluateIntertwiner e' i (word e' w).act j
        (intertwinerColumn e' i (word e' w).act j (wordLift σ e e' w x)) := by
  rw [eval_column, eval_column, D.word_action, D.coordinate_map_on_basis]

include D in
theorem post_baseChange [∀ i, NeZero (d i)] (w : List (Fin n))
    (i : Fin n) {s : ℕ} (b : Basis (Fin s) k (intertwinerSpace e i (word e w).act)) :
    ∃ b' : Basis (Fin s) K (intertwinerSpace e' i (word e' w).act),
      ∀ g : DiskBraids.colored w, (LinearMap.toMatrix b b (postcompositionAction e T i w g)).map σ =
        LinearMap.toMatrix b' b' (postcompositionAction e' T' i w g) := by
  let a := evaluateIntertwiner e i (word e w).act 0
  let r := intertwinerColumn e i (word e w).act 0
  let a' := evaluateIntertwiner e' i (word e' w).act 0
  let r' := intertwinerColumn e' i (word e' w).act 0
  let F := wordLift σ e e' w
  have ha : Function.LeftInverse r a := column_eval e i (word e w).act 0
  have ha' : Function.LeftInverse r' a' := column_eval e' i (word e' w).act 0
  have hp : ∀ x, F (a (r x)) = a' (r' (F x)) := D.projector_map i 0 w
  obtain ⟨b', hb⟩ := column_basis (wordBasis e w) (wordBasis e' w) F
    (lift_basis (σ:=σ) (e:=e) (e':=e') w) a r a' r' ha ha' hp b
  refine ⟨b', fun g => matrix_change b b' _ hb _ _ ?_⟩
  intro f
  apply ha'.injective
  rw [transportViaRetraction_map F a r a' r' ha hp]
  exact (D.loop_map w g (a f)).trans (congrArg (artinLoops e' T' w g).val
    (transportViaRetraction_map F a r a' r' ha hp f).symm)

end LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange
end
