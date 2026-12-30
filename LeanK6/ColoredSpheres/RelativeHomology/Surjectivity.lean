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

public import LeanK6.SphereIntegrality.Arithmetic.TraceLattice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A stable lattice descends through any intertwining surjection. Both the lattice and
the quotient map may depend on the operator.
-/
noncomputable section
namespace LeanK6.PeriodMaps.StableLattice

variable {k X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
variable {U : Module.End k X} {V : Module.End k Y}

theorem quotient (h : StableLattice U) (a : X →ₗ[k] Y) (ha : Function.Surjective a)
    (hinj : Function.Injective V) (he : ∀ x, a (U x) = V (a x)) : StableLattice V := by
  obtain ⟨L,fg,sp,inv⟩ := h
  refine ⟨L.map (a.restrictScalars ℤ),fg.map _,?_,?_,fun _ _ _ _ h => hinj h,?_⟩
  · change Submodule.span k (a '' (L : Set X)) = ⊤
    rw [← Submodule.map_span,sp,Submodule.map_top,LinearMap.range_eq_top.mpr ha]
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_map.mpr ⟨U x,inv.mapsTo hx,he x⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := inv.surjOn hx
    exact ⟨a z,Submodule.mem_map.mpr ⟨z,hz,rfl⟩,(he z).symm⟩

theorem representation {G : Type*} [Group G] (h : StableLattice U)
    (ρ : G →* Module.End k Y) (g : G)
    (a : X →ₗ[k] Y) (ha : Function.Surjective a) (he : ∀ x, a (U x) = ρ g (a x)) :
    StableLattice (ρ g) :=
  h.quotient a ha ((Module.End.isUnit_iff _).mp ((Group.isUnit g).map ρ)).injective he

end LeanK6.PeriodMaps.StableLattice
