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

public import LeanK6.SphereIntegrality.Arithmetic.Finite
public import LeanK6.SphereIntegrality.Arithmetic.ParabolicCriterion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The values on finitely many generators determine a crossed homomorphism. Hence the
spaces in the weight-one comparison are finite-dimensional.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent Crossing
variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V]

theorem finite_Z [Monoid.FG Γ] [FiniteDimensional K V] (ρ : Γ →* End K V) :
    FiniteDimensional K (Cochain.Z ρ) := by
  obtain ⟨s,hs,hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG Γ)
  letI : Finite s := hf
  let f : Cochain.Z ρ →ₗ[K] (s → V) := {
    toFun := fun b i => b.val i.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  apply FiniteDimensional.of_injective f
  intro b c he
  apply Subtype.ext
  funext g
  have hg : g ∈ Submonoid.closure s := by rw [hs]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g h => exact congrFun he ⟨g,h⟩
  | one =>
    have vanish (a : Cochain.Z ρ) : a.val 1 = 0 := by
      have h := a.property 1 1
      rw [one_mul,map_one,Module.End.one_apply] at h
      exact (add_left_cancel ((add_zero (a.val 1)).trans h)).symm
    exact (vanish b).trans (vanish c).symm
  | mul g h _ _ a d => rw [b.property,c.property,a,d]

theorem finite_H1 [Monoid.FG Γ] [FiniteDimensional K V] (ρ : Γ →* End K V) :
    FiniteDimensional K (Cochain.H1 ρ) := by
  letI := finite_Z ρ
  infer_instance

def Parabolic (ρ : Γ →* End K V) (s : Set Γ) :=
  Cochain.localKernel (Adjoint.adj ρ) (axes (fun _ : s => 1) (meridian s))

variable [FiniteDimensional K V] [CharZero K] [Nontrivial V]
  (ρ : Γ →* End K V) (s : Set Γ)

omit [CharZero K] [Nontrivial V] [FiniteDimensional K V] in
theorem peripheral (m : s → ℕ) (mp : ∀ i, 0 < m i)
    (power : ∀ i : s, ρ (i.val ^ m i) = 1) :
    ∀ i, (Set.range (ρ.comp (meridian s i))).Finite := by
  intro i
  letI : NeZero (m i) := ⟨(mp i).ne'⟩
  apply finite_image (m i)
  intro j
  rw [MonoidHom.comp_apply,meridian_axis,← map_pow]
  exact power i

theorem weight_one [Monoid.FG Γ] (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : Subgroup.closure s = H)
    (fin : ∀ i, (Set.range (ρ.comp (meridian s i))).Finite) :
    finrank K (Parabolic ρ s) = 0 ↔ TorsionRigid ρ s := by
  letI := finite_H1 (Adjoint.adj ρ)
  rw [Submodule.finrank_eq_zero,iff_parabolic ρ s H gen fin]; rfl

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
