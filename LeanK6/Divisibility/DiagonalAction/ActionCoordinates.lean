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
public import LeanK6.Divisibility.DiagonalAction.ActionUnit
public import LeanK6.Divisibility.DiagonalObject.SurfaceGeneral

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

variable {K H E ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring E] [HopfAlgebra K E]
  [Fintype ι] [DecidableEq ι] {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (be : Basis (ι × ι) K E) (hbe : Fits be (times t t))

local notation "𝓒" => RepCat K H
local notation "𝓔" => RepCat K E
variable {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]

open LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.Plank.SurfaceSummands
local notation "L" => first b hb be hbe
local notation "D" => last b hb be hbe
local notation "T" => pull b hb be hbe
variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def Models (R : 𝓔) (e : Basis R.V K X) (P : H → H → Module.End K X) : Prop :=
  ∀ a c, LinearMap.toMatrix e e (P a c) = T R (a ⊗ₜ[K] c)

def model (e : Basis V K X) (A B : H →ₐ[K] Module.End K X)
    (ab : ∀ a c, Commute (A a) (B c)) : 𝓔 :=
  ⟨V,Block.actionHom be hbe (Block.rep (b.tensorProduct b) (times_fits b b hb hb)
    ((LinearMap.toMatrixAlgEquiv e).toAlgHom.comp (Algebra.TensorProduct.lift A B ab)))⟩

def chart (e : Basis V K X) (A : H →ₐ[K] Matrix V V K) : H →ₐ[K] Module.End K X :=
  (LinearMap.toMatrixAlgEquiv e).symm.toAlgHom.comp A

theorem chart_matrix (e : Basis V K X) (A : H →ₐ[K] Matrix V V K) (a : H) :
    LinearMap.toMatrix e e (chart e A a) = A a :=
  (LinearMap.toMatrixAlgEquiv e).apply_symm_apply _

theorem chart_comm (R : 𝓔) (e : Basis R.V K X) :
    ∀ a c, Commute (chart e (L R) a) (chart e (D R) c) :=
  fun a c => (commute b hb be hbe R a c).map (LinearMap.toMatrixAlgEquiv e).symm

theorem chart_models (R : 𝓔) (e : Basis R.V K X) :
    Models b hb be hbe R e (fun a c => (chart e (L R) a).comp (chart e (D R) c)) := by
  intro a c
  rw [LinearMap.toMatrix_comp e e e,chart_matrix,chart_matrix,product]

theorem model_models (e : Basis V K X) (A B : H →ₐ[K] Module.End K X)
    (ab : ∀ a c, Commute (A a) (B c)) :
    Models b hb be hbe (model b hb be hbe e A B ab) e (fun a c => (A a).comp (B c)) := by
  let R := model b hb be hbe e A B ab
  let W := (LinearMap.toMatrixAlgEquiv e).toAlgHom.comp (Algebra.TensorProduct.lift A B ab)
  have eq : (T R).toLinearMap = W.toLinearMap := by
    apply (b.tensorProduct b).ext
    rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,AlgHom.toLinearMap_apply,pull_basis]
    change Block.actionHom be hbe (Block.rep _ _ W) (be (i,j)) = _
    rw [Block.basis_entry]
    exact congrArg W (Basis.tensorProduct_apply b b i j)
  intro a c
  change _ = (T R).toLinearMap (a ⊗ₜ[K] c)
  rw [eq]
  change _ = LinearMap.toMatrix e e (Algebra.TensorProduct.lift A B ab (a ⊗ₜ[K] c))
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

namespace Models
variable {b hb be hbe}
variable {R S : RepCat K E}
variable {e : Basis R.V K X} {e' : Basis S.V K Y}
  {P : H → H → Module.End K X} {Q : H → H → Module.End K Y}

theorem hom (h : Models b hb be hbe R e P) (k : Models b hb be hbe S e' Q)
    (f : X →ₗ[K] Y) :
    Rep.Hom (K := K) (J := E) R.ρ S.ρ (LinearMap.toMatrix e e' f) ↔
      ∀ a c, f.comp (P a c) = (Q a c).comp f := by
  constructor
  · intro hf a c
    apply (LinearMap.toMatrix e e').injective
    rw [LinearMap.toMatrix_comp e e e',LinearMap.toMatrix_comp e e' e',h,k]
    exact (pull_maps b hb be hbe (RepCat.ofMat (X := R) (Y := S) _ hf) (a ⊗ₜ[K] c)).symm
  · intro hf
    apply (mem_arrows be hbe _ _ _).mp
    rintro ⟨i,j⟩
    have z := congrArg (LinearMap.toMatrix e e') (hf (b i) (b j))
    rw [LinearMap.toMatrix_comp e e e',LinearMap.toMatrix_comp e e' e',h,k,
      pull_basis,pull_basis] at z
    exact z

theorem equivariant (h : Models b hb be hbe R e P) (k : Models b hb be hbe S e' Q)
    (g : R ⟶ S) :
    ∀ a c, (Matrix.toLin e e' (RepCat.mat g)).comp (P a c) =
      (Q a c).comp (Matrix.toLin e e' (RepCat.mat g)) := by
  apply (h.hom k _).mp
  rw [LinearMap.toMatrix_toLin]
  exact RepCat.maps g

end Models

def withUnit (e : Basis V K X) : Basis (V × Unit) K X :=
  e.reindex (Equiv.prodPUnit V).symm

theorem withUnit_matrix (e : Basis V K X) (f : X →ₗ[K] X) :
    LinearMap.toMatrix (withUnit e) (withUnit e) f =
      LinearMap.toMatrix e e f ⊗ₖ (1 : Matrix Unit Unit K) := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp [withUnit,LinearMap.toMatrix_apply]

variable {b hb be hbe}

theorem Models.restricted_matrix {R : 𝓔} {e : Basis R.V K X}
    {A B : H →ₐ[K] Module.End K X}
    (h : Models b hb be hbe R e (fun a c => (A a).comp (B c))) (x : H) :
    ((restrictDelta b hb be hbe).obj R).ρ x =
      LinearMap.toMatrix e e (both A B (Coalgebra.comul x)) := by
  change pull b hb be hbe R (Coalgebra.comul x) = _
  rw [← (Coalgebra.Repr.arbitrary K x).eq,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (h _ _).symm

section
variable {n : ℕ} {d : Fin n → ℕ} {b : Basis (BlockIx d) K H} {hb : Fits b (matrixTable d)}
  {be : Basis (BlockIx d × BlockIx d) K E} {hbe : Fits be (times (matrixTable d) (matrixTable d))}
  (he : read be = grid (read b) (cop (read b))) [hd : ∀ i, NeZero (d i)]

include he in
theorem Models.one_matrix {R : 𝓔} {e : Basis R.V K X}
    {A B : H →ₐ[K] Module.End K X}
    (h : Models b hb be hbe R e (fun a c => (A a).comp (B c))) (x : H) :
    (act b hb be hbe R (𝟙_ 𝓒)).ρ x =
      LinearMap.toMatrix (withUnit e) (withUnit e) (both A B (Coalgebra.comul x)) := by
  rw [unit_action b hb be hbe he,h.restricted_matrix,withUnit_matrix]

include he in
theorem Models.one_hom {R : 𝓔} {e : Basis R.V K X}
    {A B : H →ₐ[K] Module.End K X}
    (h : Models b hb be hbe R e (fun a c => (A a).comp (B c))) (f : Dual K X) :
    Rep.Hom (act b hb be hbe R (𝟙_ 𝓒)).ρ (Rep.unit K H)
      (LinearMap.toMatrix (withUnit e) (Basis.singleton Unit K) f) ↔ Invariant A B f := by
  let d := withUnit e
  let u := Basis.singleton Unit K
  have aux (a : H) :
      Rep.unit K H a * LinearMap.toMatrix d u f =
        LinearMap.toMatrix d u (Coalgebra.counit (R := K) a • f) := by
    rw [Rep.unit_apply,Matrix.smul_mul,Matrix.one_mul,map_smul]
  constructor
  · intro hf a x
    have m := hf a
    rw [h.one_matrix he,aux,← LinearMap.toMatrix_comp d d u] at m
    exact LinearMap.congr_fun ((LinearMap.toMatrix d u).injective m).symm x
  · intro hf a
    rw [h.one_matrix he,aux,← LinearMap.toMatrix_comp d d u]
    exact congrArg (LinearMap.toMatrix d u) (LinearMap.ext (fun x => (hf a x).symm))

end

end LeanK6.Divisibility.DiagonalAction
end
