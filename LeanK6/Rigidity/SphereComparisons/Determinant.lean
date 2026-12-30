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

public import LeanK6.Rigidity.FramedBraids.Units
public import LeanK6.Rigidity.PeriodMaps.Adjoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4600

/-!
# The determinant on the  constituent

The ordered disk subgroup has finite index. A finite selection of its twists generates
it. The rotations of the frames generate the torus factor, and the two kinds of
generators have finite order on every summand. Surjectivity of the framed disk map
then gives the determinant assertion for the full spherical representation.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo.Latitude

variable {α k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (p : List α) (f : Γ p →* G) (R : G →* Module.End k V)
  (θ : α → kˣ) (ρ : DiskBraids.colored p →* Module.End k V)

theorem finite_determinant (onto : Function.Surjective f)
    (read : ∀ g, R (f g) = framedAction p θ ρ g)
    (r : ℕ) (hr : r ≠ 0) (phase : ∀ i, θ i ^ r = 1) (tor : ∀ u ∈ turns p, ρ u ^ r = 1)
    (σ : G →* Module.End k W) (s : Summand σ R) :
    (Set.range (Adjoint.detChar σ)).Finite := by
  let χ := Adjoint.detChar σ
  have det (g : G) (h : R g ^ r = 1) : χ g ^ r = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change LinearMap.det (σ g) ^ r = 1
    rw [← map_pow, s.power g r h, map_one]
  letI := DiskBraids.pure_finite p
  have disk : (Set.range ((χ.comp f).comp (braid p))).Finite := by
    obtain ⟨l, gen, sub⟩ := turn_generators p
    apply finite_character (DiskBraids.pure (DiskBraids.colored p)) _ (l : Set (DiskBraids.colored p)) gen r hr
    intro t ht
    apply det
    rw [read, framedAction_braid]
    exact tor _ (sub ht)
  have frame : (Set.range ((χ.comp f).comp (wind p))).Finite := by
    apply finite_character ⊤ _ (Set.range (Torus.axis (J := Fin p.length))) Torus.generated r hr
    rintro _ ⟨i, rfl⟩
    apply det
    have h : (θ (p.get i)).val ^ r = 1 := congrArg Units.val (phase (p.get i))
    change R (f (mark p i)) ^ r = 1
    rw [read, framedAction_mark, smul_pow, one_pow, h, one_smul]
  apply (Set.Finite.image2 (· * ·) disk frame).subset
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, rfl⟩ := onto g
  obtain ⟨b, z, rfl⟩ := braid_wind p u
  rw [map_mul, map_mul]
  exact ⟨_, ⟨b, rfl⟩, _, ⟨z, rfl⟩, rfl⟩

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
end
