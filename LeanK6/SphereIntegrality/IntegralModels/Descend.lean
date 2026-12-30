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

public import LeanK6.SphereIntegrality.IntegralModels.RigidFamily

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Module Matrix

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K L Γ ι : Type*} [Field K] [Field L] [Group Γ] [Fintype ι] [DecidableEq ι]

theorem retract_scalars (f : K →+* L) : ∃ p : L →+ K, (∀ a, p (f a) = a) ∧
    ∀ a b, p (f a * b) = a * p b := by
  let := f.toAlgebra
  have h : Function.Injective (Algebra.linearMap K L) := f.injective
  obtain ⟨q,hq⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨q.toAddMonoidHom, fun a => LinearMap.congr_fun hq a, fun a b => ?_⟩
  change q (algebraMap K L a * b) = _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  rfl

theorem descend_rigid (f : K →+* L)
    (A : Γ →* Matrix ι ι K) (B : Γ →* Matrix ι ι L)
    (h : ∀ g, (A g).map f = B g) {t : Set Γ} (r : MatrixRigid B t) :
    MatrixRigid A t := by
  intro b db powers
  have d (g k : Γ) : (b (g*k)).map f = (b g).map f * B k + B g * (b k).map f := by
    rw [db,Matrix.map_add f (map_add f), Matrix.map_mul,Matrix.map_mul,h,h]
  obtain ⟨X,hX⟩ := r (fun g => (b g).map f) d (fun g hg => by
    obtain ⟨m,hm,h'⟩ := powers g hg
    exact ⟨m,hm,by rw [h',Matrix.map_zero f (map_zero f)]⟩)
  obtain ⟨p,hp,hpf⟩ := retract_scalars f
  refine ⟨X.map p, fun g => ?_⟩
  have eq := hX g
  rw [← h] at eq
  ext i j
  have a := congrArg (fun M : Matrix ι ι L => p (M i j)) eq
  simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.mul_apply,map_sub,map_sum,hp,hpf] at a
  rw [a,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm,hpf,mul_comm]
  rfl

omit [Group Γ] [Fintype ι] [DecidableEq ι] in
theorem descend_full (f : K →+* L) (A : Γ → Matrix ι ι K) (B : Γ → Matrix ι ι L)
    (h : ∀ g, (A g).map f = B g) (u : Submodule.span L (Set.range B) = ⊤) :
    Submodule.span K (Set.range A) = ⊤ := by
  classical
  obtain ⟨p,hp,hpf⟩ := retract_scalars f
  apply top_unique
  intro X _
  have hx : X.map f ∈ Submodule.span L (Set.range B) := u.symm ▸ Submodule.mem_top
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have z : X = ∑ i ∈ c.support, p (c i) • A i := by
    ext i j
    have a := congrArg (fun M : Matrix ι ι L => p (M i j)) hc
    simp only [Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,hp,
      map_sum,smul_eq_mul,← h] at a
    rw [← a,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_comm,hpf,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rw [z]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

omit [Group Γ] in
theorem map_full {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (A : Γ → M) (B : Γ → N) (f : M ≃ₗ[K] N) (h : ∀ g, f (A g) = B g)
    (u : Submodule.span K (Set.range A) = ⊤) : Submodule.span K (Set.range B) = ⊤ := by
  have e : f.toLinearMap '' Set.range A = Set.range B := by
    rw [← Set.range_comp,show (f.toLinearMap ∘ A) = B from funext h]
  rw [← e,← Submodule.map_span,u,Submodule.map_top]
  exact f.range

end SphereIntegrality
end
