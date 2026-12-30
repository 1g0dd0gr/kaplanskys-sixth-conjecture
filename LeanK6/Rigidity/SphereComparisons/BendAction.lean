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

public import LeanK6.Rigidity.SphereComparisons.Bend
public import LeanK6.Rigidity.SphereComparisons.Post
public import LeanK6.Rigidity.SphereComparisons.Padding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 5300
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4800

/-! §5.1. The braid acts by postcomposition on each multiplicity space.
Bending the source gives an equivariant isomorphism onto the fixed space
of the word with one extra, stationary, dual-coloured strand. -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral LeanK6.PeriodMaps.Padding

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J] {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)

section Singleton
variable [∀ i, NeZero (d i)] (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))
  (i : Fin n) (w : List (Fin n))
local notation "j" => duality e hs i
local notation "M" => intertwinerSpace e i (Label.act (word e w))
local notation "X" => (Label.X (word e w))

def singletonDual : (word e [j]).X ≃ₗ[k] (Fin (d i) → k) :=
  (TensorProduct.rid k (Fin (d j) → k)).trans (dualIso e hs i)

theorem singletonDual_equiv :
    Equivariant (word e [j]).act (dualAct e i) (singletonDual e hs i).toLinearMap := by
  intro z x
  exact (congrArg (dualIso e hs i) (equiv_rid (simple e j) z x)).trans
    (dualIso_equiv e hs i z _)

def multiplicityToInvariants :
    M ≃ₗ[k] invSpace (word e (w ++ [j])).act :=
  (multiplicityToInvariantsInvariant e i (word e w).act).trans
    ((onInvEquiv _ _ ((singletonDual e hs i).symm.lTensor X)
      (lift_right _ _ (word e w).act _ (equiv_symm _ _ _ (singletonDual_equiv e hs i)))).trans
    (onInvEquiv _ _ (join e w [j]) (join_equiv (letter e) w [j])))

theorem multiplicityToInvariants_read (f : M) :
    (multiplicityToInvariants e hs i w f).val =
      join e w [j] (((singletonDual e hs i).symm.lTensor X)
        (f.val.rTensor (Fin (d i) → k) (coev k (d i)))) := rfl

theorem multiplicityToInvariants_action (g : DiskBraids.colored w) (f : M) :
    artinAction e T (w ++ [j]) (padBraid (letter e) T w [j] g)
      (multiplicityToInvariants e hs i w f) = multiplicityToInvariants e hs i w (postcompositionAction e T i w g f) := by
  apply Subtype.ext
  simp only [artinAction, artinOf, MonoidHom.comp_apply, padBraid_loop, fixed_val,
    multiplicityToInvariants_read, prolong, join, coev, map_sum, LinearMap.rTensor_tmul,
    LinearEquiv.lTensor_tmul, postcompositionAction_apply, mapJoin_tmul, LinearEquiv.refl_apply]

end Singleton

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
