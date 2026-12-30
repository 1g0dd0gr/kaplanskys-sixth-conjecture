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
public import LeanK6.TensorNorms.FusionNorms.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace LeanK6.Divisibility
open Matrix Module LeanK6.Statements.Lifting LeanK6.Statements.Fusion
open scoped Kronecker

section Factor

/-- Reading one column of t with image in T. Membership in P S gives
z = w q. The defining equation of T then gives q w = ℓ(z) id_B since q
has a right inverse. No norm on the right inverse or on w is involved. -/
theorem factor_of_subT {F P B : Type} [Field F] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Nonempty B] {q : Matrix B P F}
    (hq : Function.Surjective q.mulVecLin) {g : Matrix P B F} (hg : q * g = 1)
    (z : subT q) :
    ∃ w : Matrix P B F, (∀ i j, (w * q) i j = z.val (i,j)) ∧
      q * w = ell hq z • (1 : Matrix B B F) := by
  choose f hf using (show ∀ i, ∃ v : B → F, qᵀ.mulVecLin v = fun j => z.val (i,j)
    from z.property.1)
  let w : Matrix P B F := Matrix.of f
  have hw (i j) : (w * q) i j = z.val (i,j) := by
    refine Eq.trans ?_ (congrFun (hf i) j)
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨w,hw,?_⟩
  have h : q * (w * q) = ell hq z • q := by
    ext a j
    have h := congrFun (ell_spec hq z) (a,j)
    rw [Pi.smul_apply,coevQ_apply] at h
    rw [Matrix.mul_apply,Matrix.smul_apply]
    simp only [hw]
    simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply] using h
  have eq := congrArg (· * g) h
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,hg,Matrix.mul_one,Matrix.smul_mul,hg] at eq

end Factor

namespace General
variable {K P P' B : Type} [Field K] [Fintype P] [DecidableEq P]
  [Fintype P'] [DecidableEq P'] [Fintype B] [DecidableEq B] [Nonempty B]
  {q : Matrix B P K} {q' : Matrix B P' K}

omit [DecidableEq P] [Nonempty B] [Fintype B] in
theorem linear_section (hq : Function.Surjective q.mulVecLin) :
    ∃ g : Matrix P B K, q * g = 1 := by
  choose x hx using fun i : B => hq (Pi.single i 1)
  refine ⟨Matrix.of fun i j => x j i,?_⟩
  ext i j
  refine (congrFun (hx j) i).trans ?_
  rw [Pi.single_apply,Matrix.one_apply,eq_comm]

theorem change_column (f : Matrix P P' K) (g : Matrix P' P K) (fg : f * g = 1)
    (hq : Function.Surjective q.mulVecLin) (hq' : Function.Surjective q'.mulVecLin)
    (hf : q * f = q') (z : P × P → K)
    (hz : (g ⊗ₖ fᵀ) *ᵥ z ∈ subT q') :
    ∃ h : z ∈ subT q, ell hq ⟨z,h⟩ = ell hq' ⟨_,hz⟩ := by
  obtain ⟨j,hj⟩ := linear_section hq'
  let z' : subT q' := ⟨_,hz⟩
  obtain ⟨w,hw,h⟩ := factor_of_subT hq' hj z'
  have back : (f ⊗ₖ gᵀ) *ᵥ z'.val = z := by
    change (f ⊗ₖ gᵀ) *ᵥ ((g ⊗ₖ fᵀ) *ᵥ z) = z
    rw [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,fg,
      Matrix.transpose_one,Matrix.one_kronecker_one,Matrix.one_mulVec]
  have hw' : z'.val = fun x => (w * q') x.1 x.2 := funext fun x => (hw x.1 x.2).symm
  have hg : q' * g = q := by rw [← hf,Matrix.mul_assoc,fg,Matrix.mul_one]
  have hz' : z = fun x => (f * w * q) x.1 x.2 := by
    rw [← back,hw',square_vec,← Matrix.mul_assoc,Matrix.mul_assoc (f * w),hg]
  have hfw : q * (f * w) = ell hq' z' • (1 : Matrix B B K) := by
    rw [← Matrix.mul_assoc,hf,h]
  refine ⟨hz'.symm ▸ flat_mem q _ _ hfw,ell_eq hq _ ?_⟩
  exact (congrArg (fun v => (q ⊗ₖ (1 : Matrix P P K)) *ᵥ v) hz').trans (flat_scalar q _ _ hfw)

theorem change_lift {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (f : Matrix P P' K) (g : Matrix P' P K) (fg : f * g = 1)
    (k : Matrix Y Y' K) (k' : Matrix Y' Y K) (kk' : k * k' = 1)
    (hq : Function.Surjective q.mulVecLin) (hq' : Function.Surjective q'.mulVecLin)
    (hf : q * f = q') (a : Matrix (P × P) Y K) (l : Matrix Unit Y' K)
    (h : ∀ v, ∃ hz : (g ⊗ₖ fᵀ) *ᵥ (a *ᵥ (k *ᵥ v)) ∈ subT q',
      (l *ᵥ v) () = ell hq' ⟨_,hz⟩) :
    ∃ ht : LinearMap.range a.mulVecLin ≤ subT q, ellBar hq a ht * k = l := by
  have each (v : Y' → K) : ∃ hz : a *ᵥ (k *ᵥ v) ∈ subT q, ell hq ⟨_,hz⟩ = (l *ᵥ v) () := by
    obtain ⟨hz,hl⟩ := h v
    obtain ⟨hz',eq⟩ := change_column f g fg hq hq' hf _ hz
    exact ⟨hz',eq.trans hl.symm⟩
  have ht : LinearMap.range a.mulVecLin ≤ subT q := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨h',_⟩ := each (k' *ᵥ v)
    have hv : k *ᵥ (k' *ᵥ v) = v := by rw [Matrix.mulVec_mulVec,kk',Matrix.one_mulVec]
    rw [hv] at h'
    exact h'
  refine ⟨ht,?_⟩
  ext ⟨⟩ j
  have col : ((ellBar hq a ht * k) *ᵥ Pi.single j 1) () = (l *ᵥ Pi.single j 1) () := by
    rw [← Matrix.mulVec_mulVec,ellBar_mulVec]
    exact (each (Pi.single j 1)).choose_spec
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at col
  exact col

end General
end LeanK6.Divisibility
