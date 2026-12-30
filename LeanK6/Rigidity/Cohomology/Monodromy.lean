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

public import LeanK6.Rigidity.Cohomology.Reparam
public import LeanK6.SphereIntegrality.Arithmetic.Irreducible
public import LeanK6.SphereIntegrality.Arithmetic.ProjectiveForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Changing coordinates on the open variety acts through the induced
isomorphism on the based fundamental group. This preserves irreducibility,
the determinant condition and the conclusion about a single projective
lattice over a number ring.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC

open LocalSystems.Edge LocalSystems.Common Constituent.Extension
open scoped TensorProduct NumberField

universe u v

set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 110000
set_option synthInstance.maxSize 3500
set_option maxRecDepth 5300

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

section Groups

variable {G H : Type*} [Group G] [Group H] (ρ : G →* Module.End ℂ V)
  (e : H ≃* G)

theorem irred_precompose (h : Irreducible ρ) :
    Irreducible (ρ.comp e.toMonoidHom) := by
  intro U stable ne
  refine h U ?_ ne
  intro g v hv
  obtain ⟨a, rfl⟩ := e.surjective g
  exact stable a v hv

theorem det_precompose [FiniteDimensional ℂ V]
    (h : (Set.range (Adjoint.detChar ρ)).Finite) :
    (Set.range (Adjoint.detChar (ρ.comp e.toMonoidHom))).Finite := by
  apply h.subset
  rintro _ ⟨a, rfl⟩
  exact ⟨e a, Units.ext rfl⟩

theorem projective_from_precompose (h : ProjectiveForm (ρ.comp e.toMonoidHom)) :
    ProjectiveForm ρ := by
  obtain ⟨F, fF, nF, ι, M, add, mod, fin, proj, σ, φ, compatible⟩ := h
  letI : Algebra (𝓞 F) ℂ := (ι.comp (algebraMap (𝓞 F) F)).toAlgebra
  refine ⟨F, fF, nF, ι, M, add, mod, fin, proj, σ.comp e.symm.toMonoidHom, φ, ?_⟩
  intro g x
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    using compatible (e.symm g) x

theorem projective_precompose (h : ProjectiveForm ρ) :
    ProjectiveForm (ρ.comp e.toMonoidHom) := by
  apply projective_from_precompose _ e.symm
  have a : (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
    apply MonoidHom.ext
    intro g
    exact congrArg ρ (e.apply_symm_apply g)
  rw [a]
  exact h

end Groups

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
  {I : Type v} (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I) (e : Z ≃ₜ X)
  {o : X} {p : Z} (eq : e p = o)

include eq in
theorem reparam_algebra :
    Changes.algebra (D.pullback e.toContinuousMap) p =
      (Changes.algebra D o).comp (pushHomeo e eq).toMonoidHom := by
  subst o
  apply MonoidHom.ext
  intro g
  exact congrArg LinearEquiv.toLinearMap (D.pullback_holonomy e.toContinuousMap p g)

include eq in
theorem reparam_projective
    (h : ProjectiveForm (Changes.algebra (D.pullback e.toContinuousMap) p)) :
    ProjectiveForm (Changes.algebra D o) := by
  rw [reparam_algebra D e eq] at h
  exact projective_from_precompose _ _ h

include eq in
theorem reparam_projective_iff :
    ProjectiveForm (Changes.algebra (D.pullback e.toContinuousMap) p) ↔
      ProjectiveForm (Changes.algebra D o) := by
  rw [reparam_algebra D e eq]
  exact ⟨projective_from_precompose _ _, projective_precompose _ _⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
