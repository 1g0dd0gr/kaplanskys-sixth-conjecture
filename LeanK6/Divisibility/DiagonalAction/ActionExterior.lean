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
public import LeanK6.Divisibility.DiagonalAction.ActionTrace
public import LeanK6.Divisibility.ProductActions.ExteriorTags

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open LeanK6.TraceBounds.Stage LeanK6.Ultra LeanK6.PartialTrace
open scoped Kronecker TensorProduct Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5600

variable {p : ℕ} [Fact p.Prime] {H E : Type}
  [Ring H] [HopfAlgebra (Local p) H] [Ring E] [HopfAlgebra (Local p) E]
local notation "K" => Local p
local notation "𝓒" => RepCat (Local p) H
local notation "𝓔" => RepCat (Local p) E

variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) (Local p) H)
  (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  (be : Basis (BlockIx d × BlockIx d) (Local p) E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

local notation "L₀" => operator b hb hs be hbe he

open ProductCenter

variable (V : Tag b hb)
    (hse : Function.Involutive (HopfAlgebra.antipode (Local p) (A := E)))

omit hd in
theorem left_action :
    (Tag.outL (hbe:=hbe) hs he V).act =
      toAct be hbe ((ordinary b hb be hbe).obj ⟨word V,𝟙_ 𝓒⟩).ρ := by
  refine Eq.trans ?_ (outerMatrix_act b hb be hbe ⟨word V,𝟙_ 𝓒⟩).symm
  change _ = externalAction (toAct b hb (General.rep b hb V.act).ρ) (toAct b hb (𝟙_ 𝓒).ρ)
  rw [General.rep_act,unit_act]
  rfl

omit hd in
theorem right_action :
    (Tag.outR (hbe:=hbe) hs he V).act =
      toAct be hbe ((ordinary b hb be hbe).obj ⟨𝟙_ 𝓒,word V⟩).ρ := by
  refine Eq.trans ?_ (outerMatrix_act b hb be hbe ⟨𝟙_ 𝓒,word V⟩).symm
  change _ = externalAction (toAct b hb (𝟙_ 𝓒).ρ) (toAct b hb (General.rep b hb V.act).ρ)
  rw [General.rep_act,unit_act]
  rfl

omit hd in
theorem left_factor (a c : BlockIx d) (i j : V.V × Unit) :
    (Tag.outL (hbe:=hbe) hs he V).act.mat (a,c) i j =
      counit (read b) c * V.act.mat a i.1 j.1 := by
  rw [left_action]
  refine (congrArg (fun f : Matrix (V.V × Unit) (V.V × Unit) K => f i j)
    (outer_basis b hb be hbe ⟨word V,𝟙_ 𝓒⟩ a c)).trans ?_
  change (Block.actionHom b hb V.act (b a) ⊗ₖ Rep.unit K H (b c)) i j = _
  rw [Block.basis_entry,Rep.unit_apply]
  change (V.act.mat a ⊗ₖ (counit (read b) c • (1 : Matrix Unit Unit K))) i j = _
  rcases i with ⟨i,⟨⟩⟩
  rcases j with ⟨j,⟨⟩⟩
  simp [mul_comm]

omit hd in
theorem right_factor (a c : BlockIx d) (i j : Unit × V.V) :
    (Tag.outR (hbe:=hbe) hs he V).act.mat (a,c) i j =
      counit (read b) a * V.act.mat c i.2 j.2 := by
  rw [right_action]
  refine (congrArg (fun f : Matrix (Unit × V.V) (Unit × V.V) K => f i j)
    (outer_basis b hb be hbe ⟨𝟙_ 𝓒,word V⟩ a c)).trans ?_
  change (Rep.unit K H (b a) ⊗ₖ Block.actionHom b hb V.act (b c)) i j = _
  rw [Block.basis_entry,Rep.unit_apply]
  change ((counit (read b) a • (1 : Matrix Unit Unit K)) ⊗ₖ V.act.mat c) i j = _
  rcases i with ⟨⟨⟩,i⟩
  rcases j with ⟨⟨⟩,j⟩
  simp

variable (X : Tag be hbe) (P : X.V ≃ V.V × V.V)
  (hP : perm (Local p) P ∈ arrows X.act (tagPad be hbe hs he V).act)

def presentedTrace : word X ⟶ 𝟙_ 𝓔 :=
  (presentation b hb hs be hbe he X V P hP).hom ≫ partialTrace hse (L₀ (word V))

theorem presentedTrace_mat :
    RepCat.mat (presentedTrace b hb hs be hbe he V hse X P hP) =
      Matrix.of fun (_ : Unit) z => ptr (Plank.orbit (read b) V.act ∘ P) z := by
  rw [presentedTrace,RepCat.mat_comp,trace_operator,presentation_mat]
  exact (ptr_perm (Plank.orbit (read b) V.act) P).symm

end LeanK6.Divisibility.DiagonalAction
end
