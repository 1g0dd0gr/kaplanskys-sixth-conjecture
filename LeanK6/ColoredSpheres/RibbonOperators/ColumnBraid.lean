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

public import LeanK6.Rigidity.PeriodMaps.TensorColumns
public import LeanK6.ColoredSpheres.RibbonOperators.ColumnTransport

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6200

namespace LeanK6.ColoredSpheres.Braid.Crossing
open Module HopfAlgebra TensorProduct Orbit RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral

variable {k J X B D I : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [Ring B] [Algebra k B] [Fintype D]
  (T : Crossing k J) (τ : J →ₐ[k] End k X) (b : Basis D k X)

def pairBraid : PairSpace k D ≃ₗ[k] PairSpace k D :=
  let e := (b.tensorProduct b).equivFun
  (e.symm.trans (T.block τ τ)).trans e

variable (ρ : J →ₐ[k] End k B) (u : I → X ⊗[k] B) (hu : ∀ i, u i ∈ invSpace (pair τ ρ))

include hu in
theorem negative_interchanges (hb : Channel.Braided ρ T) :
    Interchanges (vectors b u) (T.pairBraid τ b).symm.toLinearMap := by
  intro i j φ
  let e := (b.tensorProduct b).equivFun
  have h (i j : I) : (fun q : D × D => φ (vectors b u j q.2 * vectors b u i q.1)) =
      e (contract φ (T.star ρ τ (u i ⊗ₜ[k] u j))) :=
    funext fun q => (T.contract_star b ρ τ b hb (hu j) (u i) φ q.1 q.2).symm
  rw [h,h]
  change e ((T.block τ τ).symm (e.symm (e _))) = e _
  rw [LinearEquiv.symm_apply_apply]
  congr 1
  exact (contract_natural φ (T.block τ τ).symm.toLinearMap
    (T.star ρ τ (u i ⊗ₜ[k] u j))).symm.trans
      (congrArg (contract φ) (T.negative_star τ ρ τ hb (hu j) (u i)))

include hu in
theorem column_quotient [Fintype I] [Nontrivial B] (hb : Channel.Braided ρ T)
    (hc : ∀ i, IsColumn τ ρ (u i)) (hi : Function.Injective (columns k (vectors b u))) (m : ℕ) :
    ∃ π : braidOperators (T.pairBraid τ b) m →ₐ[k] placeImage k I (m+1),
      Function.Surjective π ∧
      (∀ A, Restricts (starColumns k (vectors b u) (m+1)) A.val (π A).val) ∧
      ∀ s : Fin m × Bool,
        (π ⟨braidGenerator (T.pairBraid τ b) s,
          Algebra.subset_adjoin (Set.mem_range_self s)⟩).val =
            place k I (m+1) (adjacentSwap s.1) :=
  braid_quotient (vectors b u) (T.columns_compatible τ b ρ u hb hu hc)
    (T.leftCoordinates τ b ρ) (T.crossingAction_coordinates τ b ρ) hi (T.pairBraid τ b)
    (T.negative_interchanges τ b ρ u hu hb) m

end LeanK6.ColoredSpheres.Braid.Crossing
end
