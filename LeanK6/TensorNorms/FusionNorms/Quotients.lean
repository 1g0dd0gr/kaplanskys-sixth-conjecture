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
public import LeanK6.TensorNorms.FusionNorms.Subspaces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanK6.Statements.Fusion.RepCat
open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix Module
open LeanK6.IntegralTensors.RegularMeridian
open scoped Kronecker

variable {L H : Type} [Field L] [Ring H] [HopfAlgebra L H]
    {P B X Y : RepCat L H}

namespace Stable
variable (U : Stable X)

def inducedEnd (a : H) : Module.End L (X.Vectors ⧸ U.space) :=
  U.space.mapQ U.space (X.act a) (fun {x} hx => U.closed a x hx)

theorem inducedEnd_apply (a : H) (x : X.Vectors) :
    U.inducedEnd a (U.space.mkQ x) = U.space.mkQ (X.act a x) := rfl

def quotientAction : H →ₐ[L] Module.End L (X.Vectors ⧸ U.space) :=
  AlgHom.ofLinearMap
    { toFun := U.inducedEnd
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro z
        obtain ⟨x,rfl⟩ := U.space.mkQ_surjective z
        rw [U.inducedEnd_apply, map_add, LinearMap.add_apply, map_add,
          LinearMap.add_apply,U.inducedEnd_apply,U.inducedEnd_apply]
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro z
        obtain ⟨x,rfl⟩ := U.space.mkQ_surjective z
        rw [U.inducedEnd_apply, map_smul, LinearMap.smul_apply, map_smul,
          LinearMap.smul_apply,U.inducedEnd_apply]; rfl }
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := U.space.mkQ_surjective z
      change U.inducedEnd 1 _ = U.space.mkQ x
      rw [U.inducedEnd_apply,map_one]; rfl)
    (by
      intro a b
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := U.space.mkQ_surjective z
      change U.inducedEnd (a*b) _ = U.inducedEnd a (U.inducedEnd b (U.space.mkQ x))
      rw [U.inducedEnd_apply,map_mul,U.inducedEnd_apply,U.inducedEnd_apply]; rfl)

def quotient : RepCat L H := present U.quotientAction

def π : X ⟶ U.quotient :=
  ofLinear ((coord U.quotientAction).toLinearMap.comp U.space.mkQ)
    (fun a x => act_coord U.quotientAction a (U.space.mkQ x))

theorem proj_zero_iff (x : X.Vectors) : mat U.π *ᵥ x = 0 ↔ x ∈ U.space := by
  rw [π,ofLinear_apply]
  change coord U.quotientAction (Submodule.Quotient.mk x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff,Submodule.Quotient.mk_eq_zero]

end Stable

theorem epi_of_surjective (q : P ⟶ B) (hq : Function.Surjective (mat q).mulVecLin) : Epi q where
  left_cancellation {Z} f g e := by
    apply vec_ext
    intro z
    obtain ⟨x,rfl⟩ := hq z
    have h := congrArg (fun k : P ⟶ Z => mat k *ᵥ x) e
    simp only [mat_comp,← Matrix.mulVec_mulVec] at h
    exact h

theorem surjective_of_epi (q : P ⟶ B) (hq : Epi q) : Function.Surjective (mat q).mulVecLin := by
  have ep : (image q).π = 0 := by
    apply (cancel_epi q).mp
    apply vec_ext
    intro x
    rw [mat_comp,← Matrix.mulVec_mulVec,comp_zero,mat_zero,Matrix.zero_mulVec]
    exact ((image q).proj_zero_iff _).mpr ⟨x,rfl⟩
  intro x
  exact ((image q).proj_zero_iff _).mp (by rw [ep,mat_zero,Matrix.zero_mulVec])

theorem epi_iff_surjective (q : P ⟶ B) : Epi q ↔ Function.Surjective (mat q).mulVecLin :=
  ⟨surjective_of_epi q,epi_of_surjective q⟩

end LeanK6.Statements.Fusion.RepCat
end
