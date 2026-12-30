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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchSmooth
public import LeanK6.Moduli.Stacks.Orbifolds.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms

namespace Chart

variable {A B : Type} [Groupoid.{0} A] [Groupoid.{0} B] (R : Resolution A B)

def change : R.proj ⋙ R.sectionMap ⟶ 𝟭 A where
  app x := R.liftIdentity x
  naturality {_ _} p := R.lift_natural p

theorem section_full {x y : B} (p : R.sectionMap.obj x ⟶ R.sectionMap.obj y) :
    ∃ q : x ⟶ y, R.sectionMap.map q = p := by
  refine ⟨eqToHom (R.over x).symm ≫ R.proj.map p ≫ eqToHom (R.over y),?_⟩
  apply R.proj.map_injective
  apply (cancel_mono (eqToHom (R.over y))).mp
  rw [R.map_section,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]

theorem section_semisimple (L : LocalSystem A) (ss : L.Semisimple) :
    (L.pull R.sectionMap).Semisimple :=
  fun x => (ss _).onto (f := R.sectionMap.mapVertexGroup x) (section_full R)

theorem section_classes (L : LocalSystem A) (c : L.H) :
    (L.forward (change R)).pushH ((L.pull R.sectionMap).pullH R.proj (L.pullH R.sectionMap c)) = c := by
  obtain ⟨b,rfl⟩ := L.class_surjective c
  exact L.prism_class (change R) (L.classOf b)

theorem section_injective (L : LocalSystem A) : Function.Injective (L.pullH R.sectionMap) := by
  intro c d e
  exact (section_classes R L c).symm.trans
    ((congrArg (fun u => (L.forward (change R)).pushH
      ((L.pull R.sectionMap).pullH R.proj u)) e).trans (section_classes R L d))

end Chart

open Cochain Moduli

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Twisted m r →* Module.End ℂ V)

abbrev reference : LocalSystem (Point (labelled m r)) := Point.frame (labelled m r) ρ

def system : LocalSystem (rootAtlas m r).Orb := (reference ρ).pull (rootResolution hm).sectionMap

def descend : H1 ρ →ₗ[ℂ] (system hm ρ).H :=
  ((reference ρ).pullH (rootResolution hm).sectionMap).comp (Point.frameH (N := labelled m r) ρ)

theorem semisimple (ss : Semisimple ρ) : (system hm ρ).Semisimple :=
  Chart.section_semisimple (rootResolution hm) _ (Point.frame_semisimple (N := labelled m r) ρ ss)

def trivialization : ((system hm ρ).pull (rootModel hm)).Flat (reference ρ) :=
  (reference ρ).forward (Chart.change (rootResolution hm))

theorem trivialize_class (a : H1 ρ) :
    (trivialization hm ρ).pushH ((system hm ρ).pullH (rootModel hm) (descend hm ρ a)) =
      Point.frameH (N := labelled m r) ρ a :=
  Chart.section_classes (rootResolution hm) (reference ρ) (Point.frameH (N := labelled m r) ρ a)

def read (p : Labelled m r) : (system hm ρ).fiber (rootPoint p.proj) ≃ₗ[ℂ] V :=
  (reference ρ).parallel ((rootResolution hm).liftIdentity (modelPoint p))

theorem read_T (p q : Labelled m r) (u : rootPoint p.proj ⟶ rootPoint q.proj)
    (v : (system hm ρ).fiber (rootPoint q.proj)) :
    read hm ρ p ((system hm ρ).T u v) = ρ (root_paths hm p q u) (read hm ρ q v) := by
  have h := (trivialization hm ρ).natural (modelEdge p q (root_paths hm p q u)) v
  exact (congrArg (fun a => read hm ρ p ((system hm ρ).T a v))
    (root_model_inv hm p q u)).symm.trans h

theorem read_parallel (p q : Labelled m r) (u : rootPoint p.proj ⟶ rootPoint q.proj)
    (v : (system hm ρ).fiber (rootPoint p.proj)) :
    read hm ρ q ((system hm ρ).parallel u v) = ρ (root_paths hm p q u)⁻¹ (read hm ρ p v) := by
  have h := read_T hm ρ p q u ((system hm ρ).parallel u v)
  rw [LocalSystem.T_parallel] at h
  exact (congrArg (ρ (root_paths hm p q u)⁻¹) h).trans (by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl) |>.symm

theorem read_jump {p q : Labelled m r} (g : Twisted m r) (e : g • q = p)
    (v : (system hm ρ).fiber (rootPoint q.proj)) :
    read hm ρ p ((system hm ρ).T
      (rootJump (turns m r g) ((rotate_turns g q).trans (congrArg Bundle.TotalSpace.proj e))) v) =
      ρ g (read hm ρ q v) := by
  rw [read_T hm ρ p q,root_jump hm g e]

theorem descend_injective : Function.Injective (descend hm ρ) := by
  intro a b h
  obtain ⟨p⟩ := (spheres r).exists_point m hm
  have e : Point.frameH (N := labelled m r) ρ a = Point.frameH (N := labelled m r) ρ b :=
    (Chart.section_injective (rootResolution hm) (reference ρ)) h
  exact (Point.frame_restrict (N := labelled m r) ρ a (modelPoint p)).symm.trans
    ((congrArg (Point.restrict (reference ρ) (modelPoint p)) e).trans
      (Point.frame_restrict (N := labelled m r) ρ b (modelPoint p)))

theorem descend_zero (a : H1 ρ) : descend hm ρ a = 0 ↔ a = 0 := by
  rw [← map_zero (descend hm ρ),(descend_injective hm ρ).eq_iff]


end LeanK6.Divisibility.RootForms
end
