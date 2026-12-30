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

public import LeanK6.SphereIntegrality.Arithmetic.Irreducible

@[expose] public section

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent.Extension
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

theorem orbit_span (ρ : G →* End ℂ V) (irr : Irreducible ρ) (v : V) (n : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤ := by
  apply irr
  · intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*k,by simp only [map_mul,mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h
  · intro e
    have hv : v ∈ Submodule.span ℂ (Set.range fun g => ρ g v) :=
      Submodule.subset_span ⟨1,by simp only [map_one,one_apply_eq_self]⟩
    rw [e] at hv
    exact n hv

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
