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

public import LeanK6.Rigidity.PeriodMaps.Homogeneous

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 650000

noncomputable section

namespace LeanK6.ColoredSpheres

variable {k R M N I ι γ : Type*} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module k N] [IsScalarTower k R N] [Fintype ι] [Finite γ] [Finite I]

/-- Comparison of a homogeneous bar complex with global homology using source
representatives of the projected images. -/
structure ChainComparison {C₂ C₃ C₄ : Type*} [AddCommGroup C₂] [AddCommGroup C₃]
    [AddCommGroup C₄] [Module k C₂] [Module k C₃] [Module k C₄]
    (f : M →ₗ[R] N) (π : N →ₗ[k] N)
    (b₃ : C₃ →ₗ[k] C₂) (b₄ : C₄ →ₗ[k] C₃) (R₃ : Submodule k C₃) where
  cls : LinearMap.ker b₃ →ₗ[k] N
  homogeneous : ∀ z, π (cls z) = cls z
  boundaries : ∀ z, cls z = 0 → (z : C₃) ∈ LinearMap.range b₄
  central : ∀ x : M, ∃ w : LinearMap.ker b₃, (w : C₃) ∈ R₃ ∧ cls w = π (f x)

/-- The consequence used for the period construction: high-content cycles
are sums of a central representative and a boundary. The same cutoff
works for any chain comparison in that content. -/
theorem highChains (a : Ideal R) (f : M →ₗ[R] N)
    (D : Homogeneous (N := N) k I ι γ a)
    (hf : SurjAway a f)
    {C₂ C₃ C₄ : (I → ℕ) → Type*}
    [∀ α, AddCommGroup (C₂ α)] [∀ α, AddCommGroup (C₃ α)] [∀ α, AddCommGroup (C₄ α)]
    [∀ α, Module k (C₂ α)] [∀ α, Module k (C₃ α)] [∀ α, Module k (C₄ α)]
    (b₃ : ∀ α, C₃ α →ₗ[k] C₂ α) (b₄ : ∀ α, C₄ α →ₗ[k] C₃ α)
    (R₃ : ∀ α, Submodule k (C₃ α))
    (cmp : ∀ α, ChainComparison f (D.proj α) (b₃ α) (b₄ α) (R₃ α)) :
    ∃ c : ℕ, ∀ α : I → ℕ, (∀ i, c ≤ α i) →
      LinearMap.ker (b₃ α) ≤ R₃ α ⊔ LinearMap.range (b₄ α) := by
  obtain ⟨c,hc⟩ := highSurj a f D hf
  refine ⟨c, ?_⟩
  intro α hα z hz
  let z' : LinearMap.ker (b₃ α) := ⟨z,hz⟩
  let q := cmp α
  obtain ⟨x,hx⟩ := hc α hα (q.cls z')
  obtain ⟨w,hw,hw'⟩ := q.central x
  rw [hx, q.homogeneous, q.homogeneous] at hw'
  apply Submodule.mem_sup.mpr
  refine ⟨w,hw,↑(z'-w),q.boundaries (z'-w) ?_,?_⟩
  · rw [map_sub, hw', sub_self]
  · change ↑w + (z - ↑w) = z
    exact add_sub_cancel _ _

end LeanK6.ColoredSpheres

