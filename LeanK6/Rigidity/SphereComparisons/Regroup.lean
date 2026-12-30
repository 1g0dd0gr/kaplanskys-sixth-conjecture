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

public import LeanK6.ColoredSpheres.RibbonOperators.Frame
public import Mathlib.LinearAlgebra.Dual.Defs
public import LeanK6.ColoredSpheres.RibbonOperators.Fuse
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import LeanK6.ColoredSpheres.RibbonOperators.FuseInv
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # The two sectors of the doubled word and their Haar invariant subspaces -/

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

-- The raw first-sector order is V ⊗ V*, while Mathlib contracts V* ⊗ V.
def firstDualRankOne : V ⊗[k] Module.Dual k V ≃ₗ[k] Module.End k V :=
  (TensorProduct.comm k V (Module.Dual k V)).trans (dualTensorHomEquiv k V V)

theorem firstDualRankOne_read (v : V) (ℓ : Module.Dual k V) (x : V) :
    firstDualRankOne (k := k) (v ⊗ₜ[k] ℓ) x = ℓ x • v := by
  simp only [firstDualRankOne, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    dualTensorHomEquiv_tmul]

theorem firstDualRankOne_product_action (a : J →ₐ[k] Module.End k V)
    (g h : J) (v : V) (ℓ : Module.Dual k V) :
    endAction a (g ⊗ₜ[k] h) (firstDualRankOne (k := k) (v ⊗ₜ[k] ℓ)) =
      firstDualRankOne (k := k)
        (a g v ⊗ₜ[k] (a (antipode k (A := J) h)).dualMap ℓ) := by
  apply LinearMap.ext
  intro x
  simp only [endAction_eval, firstDualRankOne_read, LinearMap.dualMap_apply, map_smul]

theorem diagonalLetter_rankOne
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (i : Fin n)
    (g h : J) (v : (letter e i).X) (ℓ : Module.Dual k (letter e i).X) :
    (diagonal e i).act (g ⊗ₜ[k] h)
      (firstDualRankOne (k := k) (v ⊗ₜ[k] ℓ)) =
    firstDualRankOne (k := k)
      ((letter e i).act g v ⊗ₜ[k]
        ((letter e i).act (antipode k (A := J) h)).dualMap ℓ) :=
  firstDualRankOne_product_action (letter e i).act g h v ℓ

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
variable {V Vd X Xd : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup Vd] [Module k Vd]
  [AddCommGroup X] [Module k X] [AddCommGroup Xd] [Module k Xd]

theorem tensorSector_shuffle_product_tmul
    (a : J →ₐ[k] Module.End k V) (ad : J →ₐ[k] Module.End k Vd)
    (b : J →ₐ[k] Module.End k X) (bd : J →ₐ[k] Module.End k Xd)
    (g h : J) (v : V) (ℓ : Vd) (x : X) (μ : Xd) :
    TensorProduct.tensorTensorTensorComm k V Vd X Xd
      (pair (pairAction a ad) (pairAction b bd) (g ⊗ₜ[k] h)
        ((v ⊗ₜ[k] ℓ) ⊗ₜ[k] (x ⊗ₜ[k] μ))) =
      (pair a b g (v ⊗ₜ[k] x)) ⊗ₜ[k] (pair ad bd h (ℓ ⊗ₜ[k] μ)) := by
  rw [pair_eq (pairAction a ad) (pairAction b bd), Crossing.prod_comul,
    pair_apply a b (ℛ k g), pair_apply ad bd (ℛ k h),
    ← (ℛ k g).eq, ← (ℛ k h).eq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    Algebra.TensorProduct.tensorTensorTensorComm_tmul, LinearMap.sum_apply, pairAction_tmul,
    TensorProduct.tensorTensorTensorComm_tmul]

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)

def dualLetter (i : Fin n) : Label k J where
  X := Module.Dual k (letter e i).X
  act := LeanK6.TraceBounds.Diagonal.dualAction k J (letter e i).act

-- The order is p. Reversal enters in the rigid pairing and the half-twist.
abbrev dualWord (p : List (Fin n)) : Label k J :=
  wordOf (dualLetter e) p

def wordSectorRegroup :
    ∀ p : List (Fin n), (doubleWord e p).X ≃ₗ[k] ((word e p).X ⊗[k] (dualWord e p).X)
  | [] => (TensorProduct.lid k k).symm
  | i :: p =>
      (TensorProduct.congr
        (firstDualRankOne (k := k) (V := (letter e i).X)).symm
        (wordSectorRegroup p)).trans
      (TensorProduct.tensorTensorTensorComm k
        (letter e i).X (dualLetter e i).X (word e p).X (dualWord e p).X)

theorem wordSectorRegroup_cons_read (i : Fin n) (p : List (Fin n))
    (v : (letter e i).X) (ℓ : (dualLetter e i).X)
    (x : (word e p).X) (μ : (dualWord e p).X) :
    wordSectorRegroup e (i :: p)
      (firstDualRankOne (k := k) (v ⊗ₜ[k] ℓ) ⊗ₜ[k]
        (wordSectorRegroup e p).symm (x ⊗ₜ[k] μ)) =
      (v ⊗ₜ[k] x) ⊗ₜ[k] (ℓ ⊗ₜ[k] μ) := by
  let A := firstDualRankOne (k := k) (V := (letter e i).X)
  let B := wordSectorRegroup e p
  let S := TensorProduct.tensorTensorTensorComm k (letter e i).X (dualLetter e i).X
    (word e p).X (dualWord e p).X
  have h :
      (TensorProduct.congr A.symm B) (A (v ⊗ₜ[k] ℓ) ⊗ₜ[k] B.symm (x ⊗ₜ[k] μ)) =
        (v ⊗ₜ[k] ℓ) ⊗ₜ[k] (x ⊗ₜ[k] μ) := by
    calc
      _ = A.symm (A (v ⊗ₜ[k] ℓ)) ⊗ₜ[k] B (B.symm (x ⊗ₜ[k] μ)) :=
        TensorProduct.congr_tmul A.symm B (A (v ⊗ₜ[k] ℓ)) (B.symm (x ⊗ₜ[k] μ))
      _ = _ := by rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  change S ((TensorProduct.congr A.symm B) (A (v ⊗ₜ[k] ℓ) ⊗ₜ[k] B.symm (x ⊗ₜ[k] μ))) = _
  exact (congrArg (fun z => S z) h).trans
    (TensorProduct.tensorTensorTensorComm_tmul k v ℓ x μ)

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

theorem rankOneInverse_equivariant
    {k J V : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (a : J →ₐ[k] Module.End k V) :
    Equivariant (endAction a) (pairAction a (LeanK6.TraceBounds.Diagonal.dualAction k J a))
      (firstDualRankOne (k := k) (V := V)).symm.toLinearMap := by
  let ρ := firstDualRankOne (k := k) (V := V)
  intro s F
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul g h =>
    obtain ⟨u,rfl⟩ := ρ.surjective F
    change ρ.symm (endAction a (g ⊗ₜ[k] h) (ρ u)) =
      pairAction a (LeanK6.TraceBounds.Diagonal.dualAction k J a) (g ⊗ₜ[k] h) (ρ.symm (ρ u))
    rw [ρ.symm_apply_apply]
    induction u using TensorProduct.inductionOn with
    | add u z hu hz => simp only [map_add, hu, hz]
    | tmul v ℓ =>
      change ρ.symm (endAction a (g ⊗ₜ[k] h) (ρ (v ⊗ₜ[k] ℓ))) =
        pairAction a (LeanK6.TraceBounds.Diagonal.dualAction k J a) (g ⊗ₜ[k] h) (v ⊗ₜ[k] ℓ)
      rw [show endAction a (g ⊗ₜ[k] h) (ρ (v ⊗ₜ[k] ℓ)) =
          ρ (a g v ⊗ₜ[k] (a (antipode k (A := J) h)).dualMap ℓ) from
        firstDualRankOne_product_action a g h v ℓ]
      rw [ρ.symm_apply_apply, pairAction_tmul] <;> rfl

theorem tensorSector_shuffle_product_equivariant
    {k J V Vd X Xd : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    [AddCommGroup V] [Module k V] [AddCommGroup Vd] [Module k Vd]
    [AddCommGroup X] [Module k X] [AddCommGroup Xd] [Module k Xd]
    (a : J →ₐ[k] Module.End k V) (ad : J →ₐ[k] Module.End k Vd)
    (b : J →ₐ[k] Module.End k X) (bd : J →ₐ[k] Module.End k Xd) :
    Equivariant (pair (pairAction a ad) (pairAction b bd)) (pairAction (pair a b) (pair ad bd))
      (TensorProduct.tensorTensorTensorComm k V Vd X Xd).toLinearMap := by
  let κ := TensorProduct.tensorTensorTensorComm k V Vd X Xd
  intro s z
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul g h =>
    have he :
        κ.toLinearMap.comp (pair (pairAction a ad) (pairAction b bd) (g ⊗ₜ[k] h)) =
          (pairAction (pair a b) (pair ad bd) (g ⊗ₜ[k] h)).comp κ.toLinearMap := by
      apply TensorProduct.ext_fourfold'
      intro v ℓ x μ
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, κ,
        TensorProduct.tensorTensorTensorComm_tmul, pairAction_tmul]
      exact tensorSector_shuffle_product_tmul a ad b bd g h v ℓ x μ
    exact congrArg (fun f => f z) he

theorem wordSectorRegroup_equivariant_cons
    {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
    (i : Fin n) (p : List (Fin n))
    (ih : Equivariant (doubleWord e p).act (pairAction (word e p).act (dualWord e p).act)
      (wordSectorRegroup e p).toLinearMap) :
    Equivariant (doubleWord e (i::p)).act
      (pairAction (word e (i::p)).act (dualWord e (i::p)).act)
      (wordSectorRegroup e (i::p)).toLinearMap := by
  let a := (letter e i).act
  let ad := (dualLetter e i).act
  let b := (word e p).act
  let bd := (dualWord e p).act
  let c := (diagonal e i).act
  let d' := (doubleWord e p).act
  let f := (firstDualRankOne (k := k) (V := (letter e i).X)).symm
  let K := wordSectorRegroup e p
  have hF : Equivariant c (pairAction a ad) f.toLinearMap :=
    rankOneInverse_equivariant a
  have hM : Equivariant (pair c d') (pair (pairAction a ad) (pairAction b bd))
      (TensorProduct.map f.toLinearMap K.toLinearMap) :=
    pair_map c (pairAction a ad) d' (pairAction b bd) f.toLinearMap K.toLinearMap hF ih
  have hS := tensorSector_shuffle_product_equivariant a ad b bd
  intro s z
  change
    (TensorProduct.tensorTensorTensorComm k _ _ _ _)
      ((TensorProduct.map f.toLinearMap K.toLinearMap) (pair c d' s z)) =
      pairAction (pair a b) (pair ad bd) s
        ((TensorProduct.tensorTensorTensorComm k _ _ _ _)
          ((TensorProduct.map f.toLinearMap K.toLinearMap) z))
  let σ := TensorProduct.tensorTensorTensorComm k (letter e i).X (dualLetter e i).X
    (word e p).X (dualWord e p).X
  let F := TensorProduct.map f.toLinearMap K.toLinearMap
  exact (congrArg (fun u => σ u) (hM s z)).trans (hS s (F z))

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

theorem wordSectorRegroup_equivariant_nil
    {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J] :
    Equivariant (trivial (k := k) (J := J ⊗[k] J))
      (pairAction (trivial (k := k) (J := J)) (trivial (k := k) (J := J)))
      (TensorProduct.lid k k).symm.toLinearMap := by
  intro s x
  induction s using TensorProduct.inductionOn with
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, map_add, hs, ht, map_add, LinearMap.add_apply]
  | tmul g h =>
    change (TensorProduct.lid k k).symm
        (trivial (k := k) (J := J ⊗[k] J) (g ⊗ₜ[k] h) x) =
      pairAction (trivial (k := k) (J := J)) (trivial (k := k) (J := J))
        (g ⊗ₜ[k] h) ((TensorProduct.lid k k).symm x)
    apply (TensorProduct.lid k k).injective
    simp only [LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply,
      pairAction_tmul, TensorProduct.lid_tmul, trivial_apply,
      TensorProduct.counit_tmul, smul_eq_mul, mul_one, one_mul, mul_assoc]
    ac_rfl

theorem wordSectorRegroup_equivariant
    {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
    (p : List (Fin n)) :
    Equivariant (doubleWord e p).act (pairAction (word e p).act (dualWord e p).act)
      (wordSectorRegroup e p).toLinearMap := by
  induction p with
  | nil => exact wordSectorRegroup_equivariant_nil
  | cons i p ih => exact wordSectorRegroup_equivariant_cons e i p ih

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section

variable {k J X Y : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (E : Integral k J) (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)

theorem productProjector_eq_tensorProjectors :
    (TensorProduct.map (invSpace a).subtype (invSpace b).subtype).comp
        (TensorProduct.map (P E a) (P E b)) =
      (invSpace (pairAction a b)).subtype.comp (P (doubleIntegral E) (pairAction a b)) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.subtype_apply, P_val]
  change a E.e x ⊗ₜ[k] b E.e y =
    pairAction a b (E.e ⊗ₜ[k] E.e) (x ⊗ₜ[k] y)
  exact (pairAction_tmul a b E.e E.e x y).symm

def productInvariants :
    invSpace (pairAction a b) ≃ₗ[k] (invSpace a ⊗[k] invSpace b) := by
  let B := TensorProduct.map (P E a) (P E b)
  let A := TensorProduct.map (invSpace a).subtype (invSpace b).subtype
  let C := P (doubleIntegral E) (pairAction a b)
  have hAB (z : X ⊗[k] Y) : A (B z) = (C z).val :=
    congrArg (fun f : X ⊗[k] Y →ₗ[k] X ⊗[k] Y => f z)
      (productProjector_eq_tensorProjectors E a b)
  have hBA₀ : B.comp A = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change B (A (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
    simp only [A, B, TensorProduct.map_tmul, Submodule.subtype_apply, P_inv]
  have hBA (z : invSpace a ⊗[k] invSpace b) : B (A z) = z :=
    congrArg (fun f : invSpace a ⊗[k] invSpace b →ₗ[k] invSpace a ⊗[k] invSpace b => f z) hBA₀
  refine LinearEquiv.ofLinear (B.comp (invSpace (pairAction a b)).subtype) (C.comp A) ?_ ?_
  · apply LinearMap.ext
    intro z
    change B (C (A z)).val = z
    calc
      _ = B (A (B (A z))) := congrArg (fun w => B w) (hAB (A z)).symm
      _ = z := by simp only [hBA]
  · apply LinearMap.ext
    intro z
    change C (A (B z.val)) = z
    have hz : A (B z.val) = z.val :=
      (hAB z.val).trans (congrArg Subtype.val (P_inv (doubleIntegral E) (pairAction a b) z))
    rw [hz]
    exact P_inv (doubleIntegral E) (pairAction a b) z

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators

variable {k J X Y : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (E : Integral k J) (a : J →ₐ[k] Module.End k X) (b : J →ₐ[k] Module.End k Y)

theorem productInvariants_symm_tmul_read
    (x : invSpace a) (y : invSpace b) :
    (productInvariants E a b).symm (x ⊗ₜ[k] y) =
      P (doubleIntegral E) (pairAction a b) (x.val ⊗ₜ[k] y.val) := by
  change P (doubleIntegral E) (pairAction a b)
    ((TensorProduct.map (invSpace a).subtype (invSpace b).subtype)
      (x ⊗ₜ[k] y)) = _
  rw [TensorProduct.map_tmul] <;> rfl

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (E : Integral k J) (e : J ≃ₐ[k] SplitAlg k d) (p : List (Fin n))

def wordProductInvariants :
    invSpace (doubleWord e p).act ≃ₗ[k]
      (invSpace (word e p).act ⊗[k] invSpace (dualWord e p).act) :=
  (onInvEquiv (doubleWord e p).act
      (pairAction (word e p).act (dualWord e p).act)
      (wordSectorRegroup e p) (wordSectorRegroup_equivariant e p)).trans
    (productInvariants E (word e p).act (dualWord e p).act)

theorem wordProductInvariants_read (w : invSpace (doubleWord e p).act) :
    wordProductInvariants E e p w =
      TensorProduct.map (P E (word e p).act) (P E (dualWord e p).act)
        (wordSectorRegroup e p w.val) := rfl

theorem wordProductInvariants_symm_tmul
    (x : invSpace (word e p).act) (y : invSpace (dualWord e p).act) :
    (wordProductInvariants E e p).symm (x ⊗ₜ[k] y) =
      P (doubleIntegral E) (doubleWord e p).act
        ((wordSectorRegroup e p).symm (x.val ⊗ₜ[k] y.val)) := by
  let a := (word e p).act
  let b := (dualWord e p).act
  let c := (doubleWord e p).act
  let ab := pairAction a b
  let f := wordSectorRegroup e p
  let E₂ := doubleIntegral E
  have hf : Equivariant c ab f.toLinearMap :=
    wordSectorRegroup_equivariant e p
  let hi : Equivariant ab c f.symm.toLinearMap := equiv_symm c ab f hf
  let z : (word e p).X ⊗[k] (dualWord e p).X := x.val ⊗ₜ[k] y.val
  have h₁ : (productInvariants E a b).symm (x ⊗ₜ[k] y) =
      P E₂ ab z :=
    productInvariants_symm_tmul_read E a b x y
  have h₂ : (onInv ab c f.symm.toLinearMap hi) (P E₂ ab z) =
      P E₂ c (f.symm z) :=
    LinearMap.congr_fun (LeanK6.PeriodMaps.InvariantIntegral.natural E₂ ab c f.symm.toLinearMap hi) z
  change (onInv ab c f.symm.toLinearMap hi)
      ((productInvariants E a b).symm (x ⊗ₜ[k] y)) = P E₂ c (f.symm z)
  rw [h₁]
  exact h₂

end LeanK6.ColoredSpheres.Braid.RibbonOperators
