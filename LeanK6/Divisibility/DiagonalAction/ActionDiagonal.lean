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
public import LeanK6.Divisibility.DiagonalAction.ActionCoordinates

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.DiagonalAction
open CategoryTheory MonoidalCategory Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.Statements.Fusion LeanK6.IntegralTensors.RegularMeridian LeanK6.RegularTrace
open scoped Kronecker TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

variable {K H E : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
variable {n : ℕ} {d : Fin n → ℕ} (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
  (be : Basis (BlockIx d × BlockIx d) K E) (hbe : Fits be (times (matrixTable d) (matrixTable d)))
  (he : read be = grid (read b) (cop (read b)))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E

open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
local notation "F" => act b hb be hbe
variable {X : Type} [AddCommGroup X] [Module K X]

section
variable [hd : ∀ i, NeZero (d i)]

namespace Models
variable {b hb be hbe}
variable {R : RepCat K E}
variable {e : Basis R.V K X} {A B : H →ₐ[K] Module.End K X}
variable (h : Models b hb be hbe R e (fun a c => (A a).comp (B c)))

include h he in
def oneEquiv :
    (F R (𝟙_ 𝓒) ⟶ 𝟙_ 𝓒) ≃ₗ[K] wholeForms A B := by
  let d := withUnit e
  let u := Basis.singleton Unit K
  let m : (F R (𝟙_ 𝓒) ⟶ 𝟙_ 𝓒) →ₗ[K] wholeForms A B :=
    { toFun := fun f => ⟨Matrix.toLin d u (RepCat.mat f),by
        apply (h.one_hom he _).mp
        change Rep.Hom _ _ (LinearMap.toMatrix d u (Matrix.toLin d u (RepCat.mat f)))
        rw [LinearMap.toMatrix_toLin]
        exact RepCat.maps f⟩
      map_add' := fun f g => Subtype.ext (map_add (Matrix.toLin d u) (RepCat.mat f) (RepCat.mat g))
      map_smul' := fun c f => Subtype.ext (map_smul (Matrix.toLin d u) c (RepCat.mat f)) }
  apply LinearEquiv.ofBijective m
  constructor
  · intro f g he
    exact RepCat.hom_ext ((Matrix.toLin d u).injective (congrArg Subtype.val he))
  · intro f
    exact ⟨RepCat.ofMat _ ((h.one_hom he f.val).mpr f.property),
      Subtype.ext (Matrix.toLin_toMatrix d u f.val)⟩

include he in
theorem oneEquiv_apply (f : F R (𝟙_ 𝓒) ⟶ 𝟙_ 𝓒) :
    (h.oneEquiv he f).val = Matrix.toLin (withUnit e) (Basis.singleton Unit K) (RepCat.mat f) := rfl

end Models
end

def diagonal : 𝓔 :=
  model b hb be hbe b.dualBasis (leftAction K H) (rightAction K H) (reg_comm K H)

local notation "B₀" => diagonal b hb be hbe

theorem diagonal_surface : (B₀).ρ = Block.actionHom be hbe (surface b hb) := rfl

theorem diagonal_act : toAct be hbe (B₀).ρ = surface b hb := by
  rw [diagonal_surface]
  exact General.rep_act be hbe _

theorem diagonal_model : Models b hb be hbe (B₀) b.dualBasis
    (fun a c => (leftAction K H a).comp (rightAction K H c)) :=
  model_models b hb be hbe _ _ _ (reg_comm K H)

def sumBasis : Basis (diagonal b hb be hbe).V K (diagSum K d) := b.dualBasis.map (sumIso b hs).symm

theorem sum_model : Models (X := diagSum K d) b hb be hbe (B₀) (sumBasis b hb hs be hbe) (onSum b hb) := by
  intro a c
  rw [← diagonal_model b hb be hbe a c]
  ext i j
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  let q := sumIso b hs
  change b.dualBasis.repr (q (onSum b hb a c (q.symm (b.dualBasis j)))) i =
    b.dualBasis.repr (leftAction K H a (rightAction K H c (b.dualBasis j))) i
  have h := LinearMap.congr_fun (sum_equivariant b hb hs a c) (q.symm (b.dualBasis j))
  change leftAction K H a (rightAction K H c (q (q.symm (b.dualBasis j)))) =
    q (onSum b hb a c (q.symm (b.dualBasis j))) at h
  rw [← h,q.apply_symm_apply]

namespace Models
variable {b hb be hbe}
variable {R : RepCat K E}
variable {e : Basis R.V K X} {A B : H →ₐ[K] Module.End K X}
variable (h : Models b hb be hbe R e (fun a c => (A a).comp (B c)))

include h hs in
def sumEquiv : (R ⟶ B₀) ≃ₗ[K] wholeLifts b hb A B := by
  let s := sumBasis b hb hs be hbe
  have k := sum_model b hb hs be hbe
  let m : (R ⟶ B₀) →ₗ[K] wholeLifts b hb A B :=
    { toFun := fun f => ⟨Matrix.toLin e s (RepCat.mat f),h.equivariant k f⟩
      map_add' := fun f g => Subtype.ext (map_add (Matrix.toLin e s) (RepCat.mat f) (RepCat.mat g))
      map_smul' := fun c f => Subtype.ext (map_smul (Matrix.toLin e s) c (RepCat.mat f)) }
  apply LinearEquiv.ofBijective m
  constructor
  · intro f g he
    exact RepCat.hom_ext ((Matrix.toLin e s).injective (congrArg Subtype.val he))
  · intro f
    exact ⟨RepCat.ofMat _ ((h.hom k f.val).mpr f.property),
      Subtype.ext (Matrix.toLin_toMatrix e s f.val)⟩

theorem sumEquiv_apply (f : R ⟶ B₀) :
    (h.sumEquiv hs f).val = Matrix.toLin e (sumBasis b hb hs be hbe) (RepCat.mat f) := rfl

end Models

end LeanK6.Divisibility.DiagonalAction
end
