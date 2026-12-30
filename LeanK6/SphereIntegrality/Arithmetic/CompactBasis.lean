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

public import LeanK6.SphereIntegrality.Arithmetic.BoundedExtension

@[expose] public section

/-! # Integral coordinates for a compact representation

Choose a tuple of translates of the basis vectors on which the absolute
value of the determinant is maximal. Replacing a column by any group
translate of any chosen vector compares the corresponding coordinate to
one. This works for the noncomplete algebraic closure of a p-adic field.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Bridge
open Module
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 180000

variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (ρ : G →* End ℂ V) (c : Lisse σ ρ)

include c

theorem compact_basis : ∃ b : Basis (Index V) ℂ V,
    ∀ (g : G) i j, ‖σ (b.repr (ρ g (b j)) i)‖ ≤ 1 := by
  classical
  let b := finBasis ℂ V
  let v (a : Index V → Index V) (x : Index V → G) (j : Index V) := ρ (x j) (b (a j))
  let d a x := ‖σ (b.det (v a x))‖
  have cont (a : Index V → Index V) : Continuous (d a) := by
    have mat : Continuous (fun x => (b.toMatrix (v a x)).map σ) := by
      apply continuous_matrix
      intro i j
      exact (c (b (a j)) (b.coord i)).comp (continuous_apply j)
    have eq : d a = fun x => ‖((b.toMatrix (v a x)).map σ).det‖ := by
      funext x
      unfold d
      rw [Basis.det_apply,RingEquiv.map_det]
      rfl
    rw [eq]
    exact mat.matrix_det.norm
  have max_fix (a : Index V → Index V) : ∃ x, ∀ y, d a y ≤ d a x := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (cont a).continuousOn
    exact ⟨x,fun y => hx (Set.mem_univ y)⟩
  choose f hf using max_fix
  letI : Nonempty (Index V → Index V) := ⟨id⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => d a (f a)) Finset.univ_nonempty
  let x := f a
  have max (k : Index V → Index V) (y : Index V → G) : d k y ≤ d a x :=
    (hf k y).trans (ha k (Finset.mem_univ _))
  have pos : 0 < d a x := by
    refine lt_of_lt_of_le ?_ (max id (fun _ => 1))
    have e : v id (fun _ => 1) = b := by
      ext i
      simp [v]
    simp [d,e,Basis.det_self]
  obtain ⟨hli,hsp⟩ := (b.is_basis_iff_det).mpr
    (isUnit_iff_ne_zero.mpr (show b.det (v a x) ≠ 0 by
      intro h
      simp [d,h] at pos))
  let B := Basis.mk hli hsp.ge
  refine ⟨B,fun g i j => ?_⟩
  have eq : Function.update (v a x) i (ρ g (B j)) =
      v (Function.update a i (a j)) (Function.update x i (g * x j)) := by
    funext k
    by_cases h : k = i
    · subst k
      simp only [Function.update_self,v,B,Basis.mk_apply,map_mul,mul_apply_eq_comp]
    simp only [Function.update_of_ne h,v]
  have cramer : b.det (v a x) * B.repr (ρ g (B j)) i =
      b.det (Function.update (v a x) i (ρ g (B j))) :=
    LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update hli hsp.ge i) _
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one]
  change ‖σ (b.det (v a x))‖ * ‖σ (B.repr (ρ g (B j)) i)‖ ≤ _
  rw [← norm_mul,← map_mul,cramer,eq]
  exact max _ _

theorem compact_realization :
    ∃ F : G →* Matrix (Index V) (Index V) (PadicAlgCl p),
      (∀ g i j, ‖F g i j‖ ≤ 1) ∧ ∀ g, (F g).trace = σ (character ρ g) := by
  obtain ⟨b,hb⟩ := compact_basis σ ρ c
  refine ⟨(matrixIn σ b).toMonoidHom.comp ρ,fun g i j => ?_,fun g => ?_⟩
  · change ‖matrixIn σ b (ρ g) i j‖ ≤ _
    rw [matrixIn_apply]
    exact hb g i j
  unfold character
  rw [LinearMap.trace_eq_matrix_trace ℂ b,AddMonoidHom.map_trace]
  rfl

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Bridge
end
