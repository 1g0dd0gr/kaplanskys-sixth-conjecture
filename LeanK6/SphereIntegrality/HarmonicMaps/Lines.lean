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

public import LeanK6.SphereIntegrality.HarmonicMaps.Building
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Parallel lines in the space of norms

Over a finite field a geodesic line lies in one apartment (`frame_line`), and
two lines at bounded distance have the same direct sum of the subspaces of
equal slope (`parallel`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

/-- The vectors whose norm grows with the exact rate `a` in both directions. -/
def band (N : ℝ → W → ℝ) (a : ℝ) : Set W := {v | ∃ C : ℝ, ∀ s, N s v ≤ C*Real.exp (a*s)}

theorem band_near {N N' : ℝ → W → ℝ} {D : ℝ} (D0 : 0 ≤ D) (h : ∀ s v, N' s v ≤ D*N s v) (a : ℝ) :
    band N a ⊆ band N' a := by
  rintro v ⟨C, hC⟩
  refine ⟨D*C, fun s => (h s v).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s) D0

theorem band_frame (b : Basis (Fin n) K W) (u z : Fin n → ℝ) (a : ℝ) :
    band (fun s => wnorm b fun i => u i+s*z i) a = Submodule.span K (b '' {i | z i = a}) := by
  ext v
  rw [SetLike.mem_coe, b.mem_span_image]
  constructor
  · rintro ⟨C, hC⟩ i hi
    have c0 : 0 < ‖b.repr v i‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hi)
    by_contra ne
    have ne : z i-a ≠ 0 := sub_ne_zero.mpr ne
    let p := ‖b.repr v i‖*Real.exp (u i)
    have p0 : 0 < p := by positivity
    have q : wnorm b (fun j => u j+C/p/(z i-a)*z j) v ≤ C*Real.exp (a*(C/p/(z i-a))) := hC (C/p/(z i-a))
    have h := (coord_le b (fun j => u j+C/p/(z i-a)*z j) v i).trans q
    have e : u i+C/p/(z i-a)*z i = u i+C/p+a*(C/p/(z i-a)) := by field_simp; ring
    rw [e, Real.exp_add, ← mul_assoc] at h
    have h := le_of_mul_le_mul_right h (Real.exp_pos _)
    rw [Real.exp_add, ← mul_assoc] at h
    have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (C/p)) p0.le
    rw [mul_add, mul_div_cancel₀ _ p0.ne'] at l
    change p*_ ≤ C at h
    linarith
  · intro h
    refine ⟨wnorm b u v, fun s => wnorm_le b _ (by have := wnorm_nonneg b u v; positivity) fun i => ?_⟩
    by_cases c0 : b.repr v i = 0
    · rw [c0, norm_zero, zero_mul]
      have := wnorm_nonneg b u v
      positivity
    · have : z i = a := h (Finsupp.mem_support_iff.mpr c0)
      rw [this, Real.exp_add, ← mul_assoc, mul_comm a s]
      exact mul_le_mul_of_nonneg_right (coord_le b u v i) (Real.exp_pos _).le

namespace Bld

theorem pt_inj {b : Basis (Fin n) K W} {u v : Fin n → ℝ} (h : pt b u = pt b v) : u = v := by
  have := dist_sq b u v
  rw [h, dist_self, zero_pow two_ne_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at this
  funext i
  have := pow_eq_zero_iff (two_ne_zero) |>.mp (this i (mem_univ i))
  linarith

/-- The points of a segment are determined by their distances. -/
theorem on_line [ProperSpace K] (b : Basis (Fin n) K W) (u v : Fin n → ℝ) (p : Bld K W n) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (h₀ : dist (pt b u) p = t*dist (pt b u) (pt b v))
    (h₁ : dist (pt b v) p = (1-t)*dist (pt b u) (pt b v)) : p = line b u v t := by
  have := bruhat_tits b u v p t0 t1
  rw [h₀, h₁] at this
  have z : dist (line b u v t) p^2 ≤ 0 := this.trans_eq (by ring)
  exact (dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm z (sq_nonneg _)))).symm

/-- Over a finite field a geodesic line lies in one apartment. -/
theorem frame_line [Finite K] [ProperSpace K] {γ : ℝ → Bld K W n} {c : ℝ} (h : ∀ s t, dist (γ s) (γ t) = c*|t-s|) :
    ∃ (b : Basis (Fin n) K W) (u z : Fin n → ℝ), ∀ s, γ s = pt b fun i => u i+s*z i := by
  have fin : Finite (Basis (Fin n) K W) := by
    obtain ⟨b, -⟩ := (γ 0).2
    have : Finite W := Finite.of_equiv _ b.equivFun.symm.toEquiv
    exact Finite.of_injective (fun b : Basis (Fin n) K W => (b : Fin n → W)) DFunLike.coe_injective
  choose B u v hu hv using fun T : ℕ => exists_common (γ (-(T+1 : ℝ))) (γ (T+1))
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber B
  have inf : (B ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hb
  -- the coordinates on a long segment
  have seg (T : ℕ) (hT : B T = b) (s : ℝ) (hs : |s| ≤ T+1) :
      γ s = pt b fun i => (u T i+v T i)/2+s*((v T i-u T i)/(2*(T+1))) := by
    have hs := abs_le.mp hs
    have T0 : (0 : ℝ) < T+1 := by positivity
    let t := (s+(T+1))/(2*(T+1))
    have e₀ : dist (γ (-(T+1 : ℝ))) (γ (T+1)) = c*(2*(T+1)) := by
      rw [h, abs_of_pos (by linarith)]; ring
    have p := on_line (B T) (u T) (v T) (γ s) (t := t) (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).mpr (by linarith))
      (by rw [← hu, ← hv, e₀, h, abs_of_nonneg (by linarith)]; simp only [t]; field_simp; ring)
      (by rw [← hu, ← hv, e₀, h, abs_of_nonpos (by linarith)]; simp only [t]; field_simp; ring)
    rw [p, line, hT]
    congr 1
    funext i
    simp only [t]; field_simp; ring
  obtain ⟨T₀, h₀⟩ := inf.nonempty
  refine ⟨b, fun i => (u T₀ i+v T₀ i)/2, fun i => (v T₀ i-u T₀ i)/(2*(T₀+1)), fun s => ?_⟩
  obtain ⟨T, hT, big⟩ := inf.exists_gt (max T₀ ⌈|s|⌉₊)
  have sT : |s| ≤ T+1 := by
    have : (⌈|s|⌉₊ : ℝ) ≤ T := by exact_mod_cast ((le_max_right _ _).trans big.le)
    linarith [Nat.le_ceil |s|]
  have a₀ := pt_inj ((seg T hT 0 (by simp; positivity)).symm.trans (seg T₀ h₀ 0 (by simp; positivity)))
  have a₁ := pt_inj ((seg T hT 1 (by simp)).symm.trans (seg T₀ h₀ 1 (by simp)))
  rw [seg T hT s sT]
  congr 1
  funext i
  have b₀ := congrFun a₀ i
  have b₁ := congrFun a₁ i
  simp only [zero_mul, add_zero, one_mul] at b₀ b₁
  rw [b₀] at b₁ ⊢
  rw [add_left_cancel b₁]

/-- Lines at bounded distance have the same subspaces of equal slope. -/
theorem parallel {b b' : Basis (Fin n) K W} {u z u' z' : Fin n → ℝ} {D : ℝ}
    (h : ∀ s : ℝ, dist (pt b fun i => u i+s*z i) (pt b' fun i => u' i+s*z' i) ≤ D) (a : ℝ) :
    Submodule.span K (b '' {i | z i = a}) = Submodule.span K (b' '' {i | z' i = a}) := by
  have le (x y : Bld K W n) (hxy : dist x y ≤ D) (v : W) : x.val v ≤ Real.exp D*y.val v := by
    obtain ⟨c, w, hy⟩ := y.2
    refine (val_le x y v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) ?_)
    rw [hy]; exact wnorm_nonneg c w v
  apply SetLike.coe_injective
  rw [← band_frame b u z a, ← band_frame b' u' z' a]
  refine Set.Subset.antisymm (band_near (Real.exp_pos D).le (fun s v => ?_) a)
    (band_near (Real.exp_pos D).le (fun s v => ?_) a)
  · exact le _ _ ((dist_comm _ _).trans_le (h s)) v
  · exact le _ _ (h s) v

end Bld
end HarmonicMaps
