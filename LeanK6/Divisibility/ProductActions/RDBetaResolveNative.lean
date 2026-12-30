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

public import LeanK6.Divisibility.ProductActions.RDBetaResolve
public import LeanK6.Divisibility.ProductActions.RDBetaNative
public import LeanK6.Divisibility.ProductActions.RDCarve

@[expose] public section
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace LeanK6.TraceBounds.Stage
open Module Matrix Coalgebra HopfAlgebra
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.TraceBounds.Diagonal
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank LeanK6.TraceBounds.Plank.ResolveBeta
open LeanK6.TraceBounds.Plank.NestedBeta LeanK6.Ultra LeanK6.PartialTrace
open scoped Matrix TensorProduct Kronecker

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
variable {n : ℕ} {d : Fin n → ℕ} [hd : ∀ k, NeZero (d k)]
variable (b : Basis (BlockIx d) (Local p) H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode (Local p) (A := H)))
local notation "K" => Local p

omit hd in
theorem realize_arrow {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (A : Action (matrixTable d) K U) (B : Action (matrixTable d) K V)
    (f : Matrix V U K) (hf : f ∈ arrows A B) (h : H) :
    f.mulVecLin.comp (realize b hb A h) = (realize b hb B h).comp f.mulVecLin := by
  let L := (LinearMap.llcomp K _ _ _ f.mulVecLin).comp (realize b hb A).toLinearMap
  let R := ((LinearMap.llcomp K _ _ _).flip f.mulVecLin).comp (realize b hb B).toLinearMap
  exact LinearMap.congr_fun (b.ext (f₁:=L) (f₂:=R) fun a => by
    apply LinearMap.toMatrix'.injective
    change LinearMap.toMatrix' (f.mulVecLin.comp (realize b hb A (b a))) =
      LinearMap.toMatrix' ((realize b hb B (b a)).comp f.mulVecLin)
    rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin]
    have ea := realize_mat b hb A a
    have eb := realize_mat b hb B a
    rw [Plank.std,LinearMap.toMatrix_eq_toMatrix'] at ea eb
    rw [ea,eb]
    exact hf a) h

omit hd in
theorem kernel_basis_expansion {V T : Type} [AddCommGroup V] [Module K V] [Fintype T] [DecidableEq T]
    (e : Basis T K V) (ρ : H →ₐ[K] End K V) (η : Dual K V) (v : V) :
    kernel ρ η v = ∑ j : T × T, (η (e j.1) * e.coord j.2 v) • kernel ρ (e.coord j.1) (e j.2) := by
  have hη : η = ∑ a, η (e a) • e.coord a := by
    simpa only [Basis.coord_apply,Basis.dualBasis_repr,Basis.coe_dualBasis] using
      (e.dualBasis.sum_repr η).symm
  have hv : v = ∑ a, e.coord a v • e a := by
    simpa only [Basis.coord_apply] using (e.sum_repr v).symm
  apply LinearMap.ext
  intro l
  simp only [Fintype.sum_prod_type,LinearMap.sum_apply,LinearMap.smul_apply,kernel_apply]
  conv_lhs =>
    rw [hη,hv]
  simp only [pureTensor,TensorProduct.sum_tmul,TensorProduct.tmul_sum,
    TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm]

variable {I : Type} [Fintype I]
variable (Y : Tag (p:=p) (H:=H) b hb) (S : I → Tag (p:=p) (H:=H) b hb)
variable (c : ∀ a, Matrix Y.V (S a).V (Local p)) (r : ∀ a, Matrix (S a).V Y.V (Local p))
variable (hc : ∀ a, c a ∈ arrows (S a).act Y.act)
variable (hr : ∀ a, r a ∈ arrows Y.act (S a).act)
variable (total : ∑ a, c a * r a = 1)

include hs hd hc hr total in
theorem orbit_carve_via_beta (z : Y.V × Y.V) :
    orbit (read b) Y.act z = ∑ a, ∑ j,
      ((c a)ᵀ ⊗ₖ r a) j z • orbit (read b) (S a).act j := by
  let τ := fun a => realize b hb (S a).act
  let ρ := realize b hb Y.act
  let e := Plank.std K Y.V
  let C := fun a => (c a).mulVecLin
  let R := fun a => (r a).mulVecLin
  have ct : (∑ a, (C a).comp (R a)) = LinearMap.id := by
    apply LinearMap.toMatrix'.injective
    simpa only [map_sum,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,Matrix.toMatrix'_mulVecLin,C,R]
      using total
  have hu := resolve_identified ρ τ C R b hb hs e
    (fun a h => realize_arrow b hb (S a).act Y.act (c a) (hc a) h)
    (fun a h => realize_arrow b hb Y.act (S a).act (r a) (hr a) h) ct
  rcases z with ⟨i,j⟩
  have hu' : kernel ρ (e.coord i) (e j) =
      ∑ a, kernel (τ a) ((C a).dualMap (e.coord i)) (R a (e j)) := by
    apply LinearMap.ext
    intro l
    have h := LinearMap.congr_fun hu (pureTensor (e.coord i) l (e j))
    simpa only [kernel_apply,resolve,LinearMap.sum_apply,LinearMap.comp_apply,tripleCut_pure] using h
  rw [orbit_eq b hb,hu',map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [kernel_basis_expansion (Plank.std K (S a).V),map_sum]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨u,v⟩ := z
  rw [map_smul,orbit_eq b hb]
  congr 1
  rw [Matrix.kronecker_apply, Matrix.transpose_apply]
  have eC : ((C a).dualMap (e.coord i)) (Plank.std K (S a).V u) = c a i u := by
    change e.coord i ((C a) (Plank.std K (S a).V u)) = _
    simpa only [e,Plank.std,C,LinearMap.toMatrix'_apply,Matrix.toMatrix'_mulVecLin,Pi.basisFun_apply,
      Basis.coord_apply,Pi.basisFun_repr] using congrFun (congrFun ((c a).toMatrix'_mulVecLin) i) u
  have eR : (Plank.std K (S a).V).coord v (R a (e j)) = r a v j := by
    simpa only [e,Plank.std,R,LinearMap.toMatrix'_apply,Matrix.toMatrix'_mulVecLin,Pi.basisFun_apply,
      Basis.coord_apply,Pi.basisFun_repr] using congrFun (congrFun ((r a).toMatrix'_mulVecLin) v) j
  rw [eC,eR]

include hs hd hc hr total in
theorem packet_carve_via_beta {D : Type} [Fintype D] [DecidableEq D] (q : Matrix (BlockIx d) D K) :
    packet Y q = ∑ a, packet (S a) q * (((c a)ᵀ ⊗ₖ r a) ⊗ₖ (1 : Matrix D D K)) := by
  ext i ⟨z,w⟩
  unfold packet
  rw [op_lift, orbit_carve_via_beta b hb hs Y S c r hc hr total]
  simp only [Matrix.sum_mul, Matrix.smul_mul,Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [op_lift,Matrix.one_apply,mul_comm]

end LeanK6.TraceBounds.Stage
end
