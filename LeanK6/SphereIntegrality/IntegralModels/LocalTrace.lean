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
open Matrix Module

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {Γ K S ι : Type*} [Group Γ] [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι]
  (e : S →ₐ[K] K) (A : Γ →* Matrix ι ι K) (Y : Γ →* Matrix ι ι S)

theorem family_intertwiner [Group.FG Γ] {t : Set Γ} (rigid : MatrixRigid A t)
    (hy : ∀ g, (Y g).map e = A g) (ht : ∀ g ∈ t, ∃ m : ℕ, 0 < m ∧ Y (g^m) = 1) :
    ∃ X : Matrix ι ι S, X.map e = 1 ∧ ∀ g, X * constants S A g = Y g * X := by
  classical
  let : Monoid.FG Γ := Group.fg_iff_monoid_fg.mp inferInstance
  obtain ⟨s,hs,fin⟩ := (Submonoid.fg_iff _).mp (Monoid.FG.fg_top (M := Γ))
  let := fin.fintype
  let a : s → Γ := Subtype.val
  have gen : Submonoid.closure (Set.range a) = ⊤ := by
    simpa only [a, Subtype.range_coe] using hs
  obtain ⟨X,hx,norm⟩ := choose_gauge e A Y a hy
  let Z := fun g => X * constants S A g - Y g * X
  let coords := fun j : s × ι × ι => Z (a j.1) j.2.1 j.2.2
  let N := Ideal.span (Set.range coords)
  let m := RingHom.ker e.toRingHom
  have fg : N.FG := Submodule.fg_span (Set.finite_range coords)
  have mem : ∀ g i k, Z g i k ∈ N :=
    mem_of_generators A Y a gen X N fun j i k => Ideal.subset_span ⟨(j,i,k),rfl⟩
  have vanish (g : Γ) (hg : g ∈ t) : ∃ n : ℕ, 0 < n ∧ Z (g^n) = 0 := by
    obtain ⟨n,hn,hn'⟩ := ht g hg
    have h : A (g ^ n) = 1 := by
      rw [← hy, hn', Matrix.map_one e (map_zero e) (map_one e)]
    have h' : constants S A (g^n) = 1 := by
      change (A _).map (algebraMap K S) = 1
      rw [h, Matrix.map_one _ (map_zero _) (map_one _)]
    exact ⟨n,hn,by simp only [Z,h',hn',mul_one,one_mul,sub_self]⟩
  have small : N ≤ m • N := by
    rw [Ideal.smul_eq_mul]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    let W := (m*N : Ideal S).restrictScalars K
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (coords j)).mp ?_
    intro f hf
    have deriv := map_mixed e A Y hy N f ((Submodule.mem_dualAnnihilator f).mp hf) X mem
    have hw := rigid (fun g => (Z g).map f) deriv (by
      intro g hg
      obtain ⟨n,hn,hn'⟩ := vanish g hg
      exact ⟨n,hn,by rw [hn', Matrix.map_zero f (map_zero f)]⟩)
    exact congrArg (fun T : Matrix ι ι K => T j.2.1 j.2.2) (norm f hw j.1)
  obtain ⟨r,hr,hr'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m N fg small
  have er : e r = 1 := by
    change e (r - 1) = 0 at hr
    rwa [map_sub,map_one,sub_eq_zero] at hr
  refine ⟨r • X,?_,fun g => ?_⟩
  · ext i k
    rw [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,er,one_mul]
    exact congrArg (fun T : Matrix ι ι K => T i k) hx
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← sub_eq_zero, ← smul_sub]
    ext i k
    exact hr' _ (mem g i k)

theorem family_trace [Group.FG Γ] {t : Set Γ} (rigid : MatrixRigid A t)
    (hy : ∀ g, (Y g).map e = A g) (ht : ∀ g ∈ t, ∃ m : ℕ, 0 < m ∧ Y (g^m) = 1) :
    ∃ d : S, e d = 1 ∧ ∀ g, d * ((Y g).trace - algebraMap K S (A g).trace) = 0 := by
  obtain ⟨X,hx,h⟩ := family_intertwiner e A Y rigid hy ht
  refine ⟨X.det, ?_, fun g => ?_⟩
  · change e.toRingHom X.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change (X.map e).det = 1
    rw [hx,det_one]
  · have tr : (constants S A g).trace = algebraMap K S (A g).trace := by
      simp [Matrix.trace,constants_apply]
    have a := congrArg (fun T => Matrix.trace (X.adjugate * T)) (h g)
    rw [Matrix.trace_mul_cycle' _ (Y g) X, ← mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, one_mul, ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, tr] at a
    rw [mul_sub, a,sub_self]

theorem family_trace_eq [Group.FG Γ] [IsDomain S] {t : Set Γ} (rigid : MatrixRigid A t)
    (hy : ∀ g, (Y g).map e = A g) (ht : ∀ g ∈ t, ∃ m : ℕ, 0 < m ∧ Y (g^m) = 1) (g : Γ) :
    (Y g).trace = algebraMap K S (A g).trace := by
  obtain ⟨d,hd,h⟩ := family_trace e A Y rigid hy ht
  have ne : d ≠ 0 := by intro z; simp [z] at hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h g)).resolve_left ne)

end SphereIntegrality
end
