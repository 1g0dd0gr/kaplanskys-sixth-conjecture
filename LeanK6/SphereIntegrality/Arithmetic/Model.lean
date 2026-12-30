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

public import LeanK6.SphereIntegrality.Arithmetic.ProjectiveForm
public import LeanK6.SphereIntegrality.Arithmetic.Denominator

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A number-field representation with integral traces and full matrix
span preserves a single projective lattice for the whole group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Common
open Module Arithmetic
universe u
variable {Γ:Type*} [Group Γ] {V:Type u} [AddCommGroup V] [Module ℂ V]

/-- The model splits after enlarging the number field. -/
def Model (τ:Γ→*End ℂ V) : Prop :=
  ∃ (F:Type) (_:Field F) (_:NumberField F) (ι:F→+*ℂ) (n:ℕ)
    (B:Γ→*Matrix (Fin n) (Fin n) F) (e:(Fin n→ℂ)≃ₗ[ℂ]V),
    (∀g x,τ g (e x)=e ((B g).map ι |>.mulVec x)) ∧
    (∀g,IsIntegral ℤ (Matrix.trace (B g))) ∧
      Submodule.span F (Set.range B)=⊤

theorem Model.projective {τ:Γ→*End ℂ V} (h:Model τ) : ProjectiveForm τ := by
  obtain ⟨F,f,j,ι,n,B,e,b,t,s⟩ := h
  obtain ⟨L,fn,pr,d,a⟩ := Low.common_lattice F n B t s
  exact of_model B L a ι τ e b fn pr d

end LeanK6.PeriodMaps.Sphere.LocalSystems.Common
end
