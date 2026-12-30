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

public import LeanK6.Divisibility.ProductActions.RDBetaNest
public import LeanK6.Divisibility.ProductActions.RDTower

@[expose] public section
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LeanK6.TraceBounds.Stage
open Module Matrix Coalgebra HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.TraceBounds.Plank.NestedBeta LeanK6.Ultra
open scoped Matrix TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
variable {n : ℕ} {d : Fin n → ℕ} [hd : ∀ k, NeZero (d k)]
variable (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode (Local p) (A := H)))
variable (Y Z : Tag (p := p) (H := H) b hb)

theorem tensor_tag_matrix (a : BlockIx d) :
    LinearMap.toMatrix ((Plank.std (Local p) Z.V).tensorProduct (Plank.std (Local p) Y.V))
      ((Plank.std (Local p) Z.V).tensorProduct (Plank.std (Local p) Y.V))
      (tensorRep (realize b hb Z.act) (realize b hb Y.act) (b a)) =
      (Z.prod Y).act.mat a := by
  let e := (Plank.std (Local p) Z.V).tensorProduct (Plank.std (Local p) Y.V)
  have pure (u v : BlockIx d) :
      LinearMap.toMatrix e e (Diagonal.pairAction (realize b hb Z.act) (realize b hb Y.act)
          (b u ⊗ₜ[(Local p)] b v)) = Z.act.mat u ⊗ₖ Y.act.mat v := by
    have he : Diagonal.pairAction (realize b hb Z.act) (realize b hb Y.act)
          (b u ⊗ₜ[(Local p)] b v) = TensorProduct.map (realize b hb Z.act (b u)) (realize b hb Y.act (b v)) := by
      apply TensorProduct.ext'; intro z y
      rw [Diagonal.pairAction_tmul,TensorProduct.map_tmul]
    rw [he]
    dsimp only [e]
    rw [TensorProduct.toMatrix_map,realize_mat,realize_mat]
  change LinearMap.toMatrix e e (Diagonal.pairAction (realize b hb Z.act) (realize b hb Y.act)
    (comul (b a))) = (Z.act.tensor (read_valid b hb) Y.act).mat a
  rw [Plank.cop_eval b]
  simp only [map_sum,map_smul,pure,Action.tensor,combine_apply]

omit hd in
theorem orbit_any_basis {U T : Type} [AddCommGroup U] [Module (Local p) U]
    [Fintype T] [DecidableEq T] (e : Basis T (Local p) U) (ρ : H →ₐ[(Local p)] End (Local p) U)
    (A : Action (matrixTable d) (Local p) T)
    (ha : ∀ a, LinearMap.toMatrix e e (ρ (b a)) = A.mat a)
    (i j : T) :
    orbit (read b) A (i,j) =
      LinearMap.toMatrix b.dualBasis b.dualBasis (kernel ρ (e.coord i) (e j)) := by
  ext a c
  have h : b.dualBasis c = b.coord c := congrFun b.coe_dualBasis c
  rw [LinearMap.toMatrix_apply,Basis.dualBasis_repr,h,kernel_apply,diagonalMap_entry]
  have ent (z : BlockIx d) : e.coord i (ρ (b z) (e j)) = A.mat z i j := by
    simpa only [LinearMap.toMatrix_apply,Basis.coord_apply] using congrArg (fun M => M i j) (ha z)
  simp only [ent]
  rfl

include hs hd in
/-- The representing isomorphism for β identifies the product of the Y and Z orbit blocks
with the orbit block of Z ⊗ Y under `Tile.pack`. -/
theorem multiply_via_nested_beta (i : Y.V × Y.V) (j : Z.V × Z.V) :
    orbit (read b) Y.act i * orbit (read b) Z.act j =
      orbit (read b) (Z.prod Y).act (Tile.pack Y.V Z.V (i,j)) := by
  letI : FiniteDimensional (Local p) H := Module.Finite.of_basis b
  let eZ := Plank.std (Local p) Z.V
  let eY := Plank.std (Local p) Y.V
  let EZ := realize b hb Z.act
  let EY := realize b hb Y.act
  let E := eZ.tensorProduct eY
  obtain ⟨i₁,i₂⟩ := i
  obtain ⟨j₁,j₂⟩ := j
  change orbit (read b) Y.act (i₁,i₂) * orbit (read b) Z.act (j₁,j₂) =
    orbit (read b) (Z.prod Y).act ((j₁,i₁),(j₂,i₂))
  rw [orbit_eq b hb,orbit_eq b hb,orbit_any_basis b E (tensorRep EZ EY) _
      (tensor_tag_matrix b hb Y Z),← LinearMap.toMatrix_mul]
  congr 1
  apply LinearMap.ext
  intro l
  have he := LinearMap.congr_fun (nested_identified eZ eY EZ EY b hb hs)
    (pureTensor (pairDual eZ eY (eZ.coord j₁) (eY.coord i₁)) l (eZ j₂ ⊗ₜ[(Local p)] eY i₂))
  rw [nested_pure] at he
  have heval : E.coord (j₁,i₁) = pairDual eZ eY (eZ.coord j₁) (eY.coord i₁) := by
    rw [← congrFun E.coe_dualBasis (j₁,i₁),← congrFun eZ.coe_dualBasis j₁,← congrFun eY.coe_dualBasis i₁]
    symm
    unfold pairDual pairedDual
    rw [LinearEquiv.trans_apply,← Basis.tensorProduct_apply]
    apply E.dualBasis.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext u
    rw [Basis.equivFun_self, Basis.equivFun_self]
  rw [heval,show E (j₂,i₂) = eZ j₂ ⊗ₜ[(Local p)] eY i₂ from Basis.tensorProduct_apply ..]
  exact he

section Tower
open LeanK6.LocalBridge LeanK6.PartialTrace
variable {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
variable {be : Basis (BlockIx d × BlockIx d) (Local p) HE} {hbe : Fits be (times (matrixTable d) (matrixTable d))}
variable (X W : Tag (p:=p) (H:=HE) be hbe) (Y₀ : Tag (p:=p) (H:=H) b hb) (P : X.V ≃ Y₀.V × Y₀.V)

include hs hd in
/-- The recurrence for `front` uses the nested evaluation of β in the successor step. -/
theorem front_grow_via_nested_beta (q : Matrix (BlockIx d) W.V (Local p)) (k : ℕ) :
    front X W (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y₀.act ∘ P)) q k =
      packet (grow Y₀ k) q * perm (Local p) (sail X W Y₀ P k) := by
  induction k with
  | zero =>
    ext i z
    rw [mul_perm_entry]
    unfold packet front
    rw [op_lift,op_lift]
    rfl
  | succ k ih =>
    ext i z
    change (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y₀.act ∘ P) *
      lift X.V (front X W (LeanK6.Flag.TensorSlots.State.op (orbit (read b) Y₀.act ∘ P)) q k)) i z = _
    rw [ih,op_lift,← Matrix.mul_assoc,mul_perm_entry,mul_perm_entry]
    change (orbit (read b) Y₀.act (P z.1) * packet (grow Y₀ k) q) i
      (sail X W Y₀ P k z.2) = _
    unfold packet
    rw [Matrix.mul_apply]
    simp_rw [op_lift]
    rw [← Matrix.mul_apply,← Matrix.mul_assoc,multiply_via_nested_beta b hb hs]
    rfl
end Tower

end LeanK6.TraceBounds.Stage
end
