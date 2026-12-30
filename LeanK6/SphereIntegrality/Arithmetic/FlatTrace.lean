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

public import LeanK6.SphereIntegrality.Arithmetic.TorsionDeformations
public import LeanK6.SphereIntegrality.Arithmetic.FieldMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! If first-order deformations preserving peripheral power relations
are inner, every trace is infinitesimally stationary along every
specialization. Applied over the coefficient field itself this proves
algebraicity, with no finite-generation hypothesis on the group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module
variable {Γ K V I : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] (b : Basis I K V) (τ : Γ →* Module.End K V) (s : Set Γ)

theorem flatTrace (rigid : TorsionRigid τ s)
    {R : Type*} [CommRing R] (u : Γ →* Matrix I I R)
    (power : ∀ t ∈ s, ∃ m : ℕ, 0 < m ∧ u (t ^ m) = 1)
    (e : R →+* K) (same : ∀ g, (u g).map e = LinearMap.toMatrix b b (τ g))
    (d : R →+ K) (one : d 1 = 0) (leib : ∀ a c, d (a*c) = d a*e c + e a*d c)
    (g : Γ) : d ((u g).trace) = 0 := by
  let E := LinearMap.toMatrixAlgEquiv b
  let w (h : Γ) := E.symm ((u h).map d)
  have hw (h : Γ) : E (w h) = (u h).map d := E.apply_symm_apply _
  have hu (h : Γ) : E (τ h) = (u h).map e := (same h).symm
  have dw : Differential τ w := by
    intro a c
    apply E.injective
    rw [map_add,map_mul,map_mul,hw,hw,hw,hu,hu,map_mul]
    ext i j
    simp only [Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply,map_sum,leib,
      Finset.sum_add_distrib]
  have pw (t : Γ) (ht : t ∈ s) : ∃ m : ℕ, 0 < m ∧ w (t ^ m) = 0 := by
    obtain ⟨m,hm,h⟩ := power t ht
    refine ⟨m,hm,E.injective ?_⟩
    rw [hw,h,map_zero]
    ext i j
    simp only [Matrix.map_apply,Matrix.one_apply,Matrix.zero_apply,apply_ite d,one,map_zero,
      ite_self]
  have t := trace_zero τ s rigid w dw pw g
  rw [LinearMap.trace_eq_matrix_trace K b] at t
  change (E (w g)).trace = 0 at t
  rw [hw] at t
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum] using t

omit [Fintype I] [DecidableEq I] in
theorem algebraic [CharZero K] [FiniteDimensional K V] (rigid : TorsionRigid τ s)
    (power : ∀ t ∈ s, IsOfFinOrder (τ t)) (g : Γ) :
    IsAlgebraic ℚ (LinearMap.trace K V (τ g)) := by
  by_contra h
  obtain ⟨f,hf,_,he⟩ := move _ h
  let d : K →+ K := {
    toFun x := TrivSqZeroExt.snd (f x)
    map_add' _ _ := by rw [map_add,TrivSqZeroExt.snd_add]
    map_zero' := by rw [map_zero,TrivSqZeroExt.snd_zero] }
  let c := finBasis K V
  let E := LinearMap.toMatrixAlgEquiv c
  let u := E.toAlgHom.toMonoidHom.comp τ
  have pow' (t : Γ) (ht : t ∈ s) : ∃ m : ℕ, 0 < m ∧ u (t ^ m) = 1 := by
    obtain ⟨m,hm,ho⟩ := (power t ht).exists_pow_eq_one
    refine ⟨m,hm,?_⟩
    change E (τ (t^m)) = 1
    rw [map_pow,ho,map_one]
  have zero : d (LinearMap.trace K V (τ g)) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K c]
    apply flatTrace c τ s rigid u pow' (RingHom.id K) (fun _ => rfl) d _ _ g
    · change TrivSqZeroExt.snd (f 1) = 0
      rw [map_one,TrivSqZeroExt.snd_one]
    · intro a c
      change TrivSqZeroExt.snd (f (a*c)) =
        TrivSqZeroExt.snd (f a) * c + a * TrivSqZeroExt.snd (f c)
      rw [map_mul,TrivSqZeroExt.snd_mul,hf,hf,op_smul_eq_mul,smul_eq_mul,add_comm]
  exact one_ne_zero (he.symm.trans zero)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
