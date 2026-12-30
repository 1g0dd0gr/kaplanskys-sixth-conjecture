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

public import LeanK6.Moduli.MarkedSpheres.Induced

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Copies
open Presentation

variable {A B : Cover} [TopologicalSpace A.space] [TopologicalSpace B.space]
  [ContinuousConstSMul A.group A.space]
  (Q : Type) [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]

theorem insert_equiv :
    (atlasMap (insert Q A) (insert_continuous Q A)).induced.IsEquivalence := by
  have h := collapse_presentation Q A
  have h₁ : (atlasMap (collapse Q A) h.cont).induced.IsEquivalence :=
    h.refinement.projection_equivalence
  have h₂ : ((atlasMap (insert Q A) (insert_continuous Q A)).induced ⋙
      (atlasMap (collapse Q A) h.cont).induced).IsEquivalence := by
    rw [induced_comp]
    change (atlasMap (identity A) continuous_id).induced.IsEquivalence
    rw [Presentation.induced_id]
    infer_instance
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (atlasMap (collapse Q A) h.cont).induced

variable (f : Cover.Map A B) (ab : ∀ g h : B.group, g*h = h*g)

omit [TopologicalSpace A.space] [TopologicalSpace B.space] [ContinuousConstSMul A.group A.space] in
theorem restrict_enlarge : (enlarge f ab).comp (insert B.group A) = f := by
  cases f
  simp only [Cover.Map.comp,Cover.Map.mk.injEq]
  exact ⟨MonoidHom.ext fun _ => one_mul _,funext fun _ => one_smul _ _⟩

variable [TopologicalSpace B.group] [DiscreteTopology B.group] [ContinuousConstSMul B.group B.space]

include ab in
theorem equivalence (c : Continuous f.map) (o : IsOpenMap f.map)
    (i : IsLocallyInjective f.map) (surj : ∀ b : B.space, ∃ (g : B.group) (x : A.space), g • f.map x = b)
    (lift : ∀ x y (g : B.group), g • f.map y = f.map x →
      ∃! u : A.group, f.hom u = g ∧ u • y = x) :
    (atlasMap f c).induced.IsEquivalence := by
  have h := presentation f ab c o i surj lift
  have h₁ : (atlasMap (enlarge f ab) h.cont).induced.IsEquivalence :=
    h.refinement.projection_equivalence
  have h₂ := insert_equiv (A:=A) B.group
  have u : ((atlasMap (insert B.group A) (insert_continuous B.group A)).induced ⋙
      (atlasMap (enlarge f ab) h.cont).induced).IsEquivalence := inferInstance
  rw [induced_comp,functorial _ _ (hg:=c) (restrict_enlarge f ab)] at u
  exact u

end Copies

end LeanK6.Divisibility.Moduli
end
