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

public import LeanK6.Rigidity.Cohomology.Sphere.SNCRigidFramed
public import LeanK6.Rigidity.FramedBraids.Action
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The r-th power test for a rigid framed loop uses its position turn in the colored
Artin group. Each frame winding contributes an r-th root of unity.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid DiskBraids
open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open Geo Geo.PointCollisions
open Set
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 190000
set_option linter.unusedSectionVars false

variable {α : Type*} (w : List α)

def atLoop {x : Ordered w.length}
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w x))
    (p : Path x x) : Γ w :=
  PointCollisions.around stem (p.map (deck w).cont)

theorem forget_atLoop {x : Ordered w.length}
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w x))
    (p : Path x x) :
    forget w (atLoop w stem p) =
      artin w (PointCollisions.around (stem.map (bare_cont w))
        ((p.map continuous_fst).map (ccont w))) := by
  change artin w (push (bare_cont w) (basepoint w)
    (loop ((stem.trans (p.map (deck w).cont)).trans stem.symm))) = _
  rw [push_loop,Path.map_trans,Path.map_trans,←Path.map_symm]
  rfl

def rigidLoop (S : Finset (Fin w.length)) (c : ℂ) {r : ℝ}
    (x : Rotate.Cell (Rotate.regions S c r)) (f : Frames w.length)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x.val,f))) : Γ w :=
  atLoop w stem (Rotate.rigidFramed S c x f)

theorem rigidLoop_turn_inverse (S : Finset (Fin w.length)) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (x : Rotate.Cell (Rotate.regions S c r)) (f : Frames w.length)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x.val,f))) :
    (forget w (rigidLoop w S c x f stem))⁻¹ ∈ turns w := by
  obtain ⟨g,hg⟩ := Rotate.rigid_colored_artin w S c hr x (stem.map (bare_cont w))
  rw [rigidLoop,forget_atLoop,Rotate.rigidFramed_points]
  refine ⟨g⁻¹,0,S.card,?_,?_⟩
  · simpa only [zero_add,Fintype.card_fin] using S.card_le_univ
  · rw [Subgroup.coe_inv,hg]
    group

def frameOnlyLoop (x : Conf w.length) (f : Frames w.length) (p : Path f f)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x,f))) : Γ w :=
  atLoop w stem ((Path.refl x).prod p)

theorem frameOnlyLoop_forget (x : Conf w.length) (f : Frames w.length) (p : Path f f)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x,f))) :
    forget w (frameOnlyLoop w x f p stem) = 1 := by
  rw [frameOnlyLoop,forget_atLoop]
  let a := stem.map (bare_cont w)
  change artin w (loop ((a.trans (Path.refl _)).trans a.symm)) = 1
  have e := (Path.Homotopy.transRefl a).hcomp (Path.Homotopy.refl a.symm)
  have u : loop ((a.trans (Path.refl _)).trans a.symm) = 1 :=
    (PathClasses.hom (e.trans (Path.Homotopy.reflTransSymm a).symm)).trans (PathClasses.refl _)
  rw [u,map_one]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (θ : α → kˣ) (ρ : DiskBraids.colored w →* Module.End k V) (r : ℕ) (phase : ∀ i, θ i ^ r = 1)

include phase in
theorem framedAction_pow_forget (g : Γ w) :
    (framedAction w θ ρ g)^r = (ρ (forget w g))^r := by
  obtain ⟨b,z,rfl⟩ := braid_wind w g
  have hc : ((windingScalar w θ z).val)^r = 1 :=
    congrArg Units.val (windingScalar_power w θ r phase z)
  rw [framedAction_pair,smul_pow,hc,one_smul,map_mul,forget_braid,forget_wind,mul_one]

include phase in
theorem framedAction_pow_of_forget (g : Γ w) (h : (ρ (forget w g))^r = 1) :
    (framedAction w θ ρ g)^r = 1 :=
  (framedAction_pow_forget w θ ρ r phase g).trans h

private theorem pow_of_inverse (g : DiskBraids.colored w) (h : (ρ (g⁻¹))^r = 1) :
    (ρ g)^r = 1 := by
  rw [←map_pow] at h ⊢
  calc
    ρ (g^r) = ρ (g^r) * ρ ((g⁻¹)^r) := by rw [h,mul_one]
    _ = 1 := by rw [←map_mul,inv_pow,mul_inv_cancel,map_one]

include phase in
theorem rigidLoop_pow (kill : ∀ b ∈ turns w, (ρ b)^r = 1)
    (S : Finset (Fin w.length)) (c : ℂ) {R : ℝ} (hr : 0 < R)
    (x : Rotate.Cell (Rotate.regions S c R)) (f : Frames w.length)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x.val,f))) :
    (framedAction w θ ρ (rigidLoop w S c x f stem))^r = 1 :=
  framedAction_pow_of_forget w θ ρ r phase _ (pow_of_inverse w ρ r _
    (kill _ (rigidLoop_turn_inverse w S c hr x f stem)))

include phase in
theorem frameOnlyLoop_pow (x : Conf w.length) (f : Frames w.length) (p : Path f f)
    (stem : Path (projectFramed w (startPoint w.length)) (projectFramed w (x,f))) :
    (framedAction w θ ρ (frameOnlyLoop w x f p stem))^r = 1 := by
  rw [framedAction_pow_forget w θ ρ r phase,frameOnlyLoop_forget,map_one,one_pow]

def framedAuto : Γ w →* (V ≃ₗ[k] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp
    (framedAction w θ ρ).toHomUnits

theorem framedAuto_end (g : Γ w) : (framedAuto w θ ρ g).toLinearMap = framedAction w θ ρ g := rfl

theorem framedAuto_pow (g : Γ w) (h : (framedAction w θ ρ g)^r = 1) :
    (framedAuto w θ ρ g)^r = 1 := by
  rw [←map_pow]
  apply LinearEquiv.toLinearMap_injective
  rw [framedAuto_end,map_pow,h]
  rfl

theorem framedAuto_torsionLift (hr : 0 < r) (g : Γ w)
    (h : (framedAction w θ ρ g)^r = 1) :
    SNC.TorsionLift (framedAuto w θ ρ) g := by
  refine ⟨{g},1,finite_singleton _,one_ne_zero,?_,?_,?_⟩
  · rintro a ha b hb
    obtain rfl := mem_singleton_iff.mp ha
    obtain rfl := mem_singleton_iff.mp hb
    exact Commute.refl _
  · rintro a ha
    have eq := mem_singleton_iff.mp ha
    subst a
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,framedAuto_pow w θ ρ r g h⟩
  · rw [pow_one]
    exact Subgroup.subset_closure (mem_singleton _)

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
end
