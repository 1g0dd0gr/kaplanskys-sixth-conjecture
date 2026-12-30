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

public import LeanK6.SphereIntegrality.Arithmetic.Powers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Continuity and finite image of determinants after profinite
extension.  Finite determinant on the geometric subgroup alone would
not suffice for the existence theorem for companions. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Adjoint
variable {G Γ V : Type*} [Group Γ] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem det_continuous (ρ : G →* End ℂ V) (c : Lisse σ ρ) :
    Continuous (fun g => σ (LinearMap.det (ρ g))) := by
  have e : (fun g => σ (LinearMap.det (ρ g))) =
      (fun g => (matrixAt σ V (ρ g)).det) := by
    funext g
    rw [← LinearMap.det_toMatrix (finBasis ℂ V),RingEquiv.map_det]
    rfl
  rw [e]
  exact ((lisse_iff σ ρ).mp c).matrix_det

theorem det_finite (ρ : G →* End ℂ V) (c : Lisse σ ρ)
    (δ : Γ →* G) (hd : DenseRange δ)
    (hf : (Set.range (detChar (ρ.comp δ))).Finite) :
    (Set.range (detChar ρ)).Finite := by
  let E : ℂˣ → PadicAlgCl p := fun a => σ a.val
  have cl := (hf.image E).isClosed
  refine hf.subset ?_
  rintro _ ⟨g,rfl⟩
  have mem : E (detChar ρ g) ∈ E '' Set.range (detChar (ρ.comp δ)) :=
    hd.induction_on g (cl.preimage (det_continuous σ ρ c))
      (fun a => ⟨_,⟨a,rfl⟩,rfl⟩)
  obtain ⟨a,ha,eq⟩ := mem
  rwa [show detChar ρ g = a from Units.ext (σ.injective eq).symm]

theorem det_hat (U : (End ℂ V)ˣ) (d : LinearMap.det U.val = 1)
    (R : Hat →* End ℂ V) (c : Lisse σ R) (eq : R.comp (iota Cyclic) = steps U) (z : Hat) :
    LinearMap.det (R z) = 1 := by
  apply σ.injective
  refine (dense Cyclic).induction_on z
    (isClosed_eq (det_continuous σ R c) (continuous_const (y:=σ 1))) ?_
  intro n
  change σ (LinearMap.det ((R.comp (iota Cyclic)) n)) = σ 1
  rw [eq,step_det _ d]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
