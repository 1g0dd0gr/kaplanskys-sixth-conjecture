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

public import LeanK6.Divisibility.ProductActions.RDBoard
public import LeanK6.Algebra.Splittings.Intertwiner

@[expose] public section
noncomputable section
namespace LeanK6.TraceBounds.Plank.SurfaceSummands
open Module Matrix HopfAlgebra LeanK6.RegularTrace
open LeanK6.GroundField LeanK6.Power.Half LeanK6.TraceBounds.Diagonal
open scoped Matrix

variable {K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
variable {n : ℕ} {d : Fin n → ℕ}

def revIx (a : BlockIx d) : BlockIx d := ⟨a.1, a.2.2, a.2.1⟩

theorem revIx_revIx (a : BlockIx d) : revIx (revIx a) = a := rfl

def exchange (K : Type) [Field K] (d : Fin n → ℕ) :
    (BlockIx d → K) ≃ₗ[K] (BlockIx d → K) where
  toFun f a := f (revIx a)
  invFun f a := f (revIx a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def preS (hs : Function.Involutive (antipode K (A := H))) :
    Dual K H ≃ₗ[K] Dual K H where
  toFun l := l.comp (antipode K)
  invFun l := l.comp (antipode K)
  left_inv l := LinearMap.ext fun h => congrArg l (hs h)
  right_inv l := LinearMap.ext fun h => congrArg l (hs h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
variable (hs : Function.Involutive (antipode K (A := H)))

/-- The block (j,r,s) pairs e_r in J with e^s in J*. The target uses the basis and
antipode of `Plank.surface`. -/
def phi : (BlockIx d → K) ≃ₗ[K] Dual K H :=
  (exchange K d).trans (b.dualBasis.equivFun.symm.trans (preS hs))

theorem inverse_entry (l : Dual K H) (a : BlockIx d) :
    (phi b hs).symm l a = l (antipode K (b (revIx a))) := by
  change b.dualBasis.equivFun (l.comp (antipode K)) (revIx a) = _
  exact b.dualBasis_equivFun _ _

theorem along_basis (y : BlockIx d → K) (a : BlockIx d) :
    phi b hs y (antipode K (b a)) = y (revIx a) := by
  exact (inverse_entry b hs (phi b hs y) (revIx a)).symm.trans
    (congrFun ((phi b hs).symm_apply_apply y) (revIx a))

include hb in
theorem unitCoeff_sum (y : BlockIx d → K) :
    phi b hs y 1 = ∑ a : BlockIx d, ((matrixTable d).unitCoeff a : K) * y (revIx a) := by
  have hu : (∑ a, b.coord a (1:H) • b a) = 1 := b.sum_repr _
  calc
    _ = phi b hs y (antipode K (∑ a, b.coord a (1:H) • b a)) := by rw [hu,antipode_one]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,along_basis,hb.1]

include hb in
theorem sum_right_evaluations (y : BlockIx d → K) :
    phi b hs y 1 = ∑ i : Fin n, ∑ r : Fin (d i), y ⟨i,r,r⟩ := by
  rw [unitCoeff_sum b hb hs]
  simp [Fintype.sum_sigma,Fintype.sum_prod_type,matrixTable,revIx,ite_mul]

variable {U : Type} [AddCommGroup U] [Module K U]

def coeff (ρ : H →ₐ[K] Module.End K U) (v : U) (η : Dual K U) : Dual K H where
  toFun h := η (ρ (antipode K h) v)
  map_add' x y := by simp [map_add,LinearMap.add_apply]
  map_smul' c x := by simp [map_smul,LinearMap.smul_apply]

abbrev rep (i : Fin n) := Plank.realize b hb (Split.scalarUnit K d i)

/-- Simple-tensor coordinates on the matrix units before the twist. -/
def cell (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) : BlockIx d → K :=
  fun a => η (rep b hb i (b (revIx a)) v)

theorem rep_matrix (i : Fin n) (a : BlockIx d) (v : Fin (d i) → K) :
    rep b hb i (b a) v = (Split.scalarUnit K d i).mat a *ᵥ v := by
  have e := Plank.realize_mat b hb (Split.scalarUnit K d i) a
  rw [Plank.std,LinearMap.toMatrix_eq_toMatrix'] at e
  rw [← e,LinearMap.toMatrix'_mulVec]

theorem cell_at (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K))
    (r s : Fin (d i)) :
    cell b hb i v η ⟨i,r,s⟩ = v r * η (Pi.single s 1) := by
  rw [cell,rep_matrix]
  change η ((Split.scalarUnit K d i).mat ⟨i,s,r⟩ *ᵥ v) = _
  rw [Split.unit_diag]
  have eq : (Matrix.single s r (1:K)) *ᵥ v = v r • Pi.single s 1 := by
    ext k
    by_cases h : k = s
    · subst k
      simp [Matrix.mulVec,dotProduct,Matrix.single,Pi.single_apply,ite_mul]
    · simp [Matrix.mulVec,dotProduct,Matrix.single,Pi.single_apply,ite_mul,h,Ne.symm h]
  rw [eq,map_smul,smul_eq_mul]

theorem cell_off (i j : Fin n) (hne : j ≠ i) (r s : Fin (d j))
    (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) :
    cell b hb i v η ⟨j,r,s⟩ = 0 := by
  rw [cell,rep_matrix]
  change η ((Split.scalarUnit K d i).mat ⟨j,s,r⟩ *ᵥ v) = _
  rw [Split.unit_off hne,Matrix.zero_mulVec,map_zero]

theorem phi_cell (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) :
    phi b hs (cell b hb i v η) = coeff (rep b hb i) v η := by
  apply (phi b hs).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext a
  rw [inverse_entry]
  change η (rep b hb i (b (revIx a)) v) =
    η (rep b hb i (antipode K (antipode K (b (revIx a)))) v)
  rw [hs]

theorem left_cell (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) (a : H) :
    leftAction K H a (phi b hs (cell b hb i v η)) =
    phi b hs (cell b hb i (rep b hb i a v) η) := by
  rw [phi_cell,phi_cell]
  ext h
  change η (rep b hb i (antipode K (antipode K a*h)) v) =
    η (rep b hb i (antipode K h) (rep b hb i a v))
  rw [antipode_product,hs,map_mul]; rfl

theorem right_cell (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) (c : H) :
    rightAction K H c (phi b hs (cell b hb i v η)) =
    phi b hs (cell b hb i v (dualAction K H (rep b hb i) c η)) := by
  rw [phi_cell,phi_cell]
  ext h
  change η (rep b hb i (antipode K (h*c)) v) =
    η (rep b hb i (antipode K c) (rep b hb i (antipode K h) v))
  rw [antipode_product,map_mul]; rfl

theorem beta_cell (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K)) :
    phi b hs (cell b hb i v η) 1 = η v := by
  rw [phi_cell]
  change η (rep b hb i (antipode K 1) v) = η v
  rw [antipode_one,map_one]; rfl


theorem actual_surface (i : Fin n) (v : Fin (d i) → K) (η : Dual K (Fin (d i) → K))
    (a c : BlockIx d) :
    (Plank.surface b hb).mat (a,c) *ᵥ b.dualBasis.equivFun (phi b hs (cell b hb i v η)) =
    b.dualBasis.equivFun (phi b hs (cell b hb i (rep b hb i (b a) v)
      (dualAction K H (rep b hb i) (b c) η))) := by
  have chart (A : Module.End K (Dual K H)) (l : Dual K H) :
      LinearMap.toMatrix b.dualBasis b.dualBasis A *ᵥ b.dualBasis.equivFun l =
        b.dualBasis.equivFun (A l) := by
    ext k
    exact congrFun (LinearMap.toMatrix_mulVec_repr b.dualBasis b.dualBasis A l) k
  rw [Plank.surface_mat,← Matrix.mulVec_mulVec]
  change LinearMap.toMatrix b.dualBasis b.dualBasis _ *ᵥ
    (LinearMap.toMatrix b.dualBasis b.dualBasis _ *ᵥ _) = _
  rw [chart,chart,right_cell,left_cell]

end LeanK6.TraceBounds.Plank.SurfaceSummands
end
