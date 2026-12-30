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

public import LeanK6.ColoredSpheres.TensorActions.Motions

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! §4.1. The ordered motions act on every word of labels on which the curl
acts trivially through the elements of the tensor powers. -/
noncomputable section
namespace LeanK6.PeriodMaps.Tensor
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open TensorProduct Coalgebra HopfAlgebra
universe u w

variable {k : Type u} [Field k] {D : Type u} [Ring D] [HopfAlgebra k D] [Module.Finite k D]
  {I : Type w} (C : I → Label k D) (T : Crossing k D)

section Values
variable (hs : Function.Involutive (antipode k (A := D)))
include hs

/-- The ordered braids act on every word through their elements. -/
theorem tracks_value (p : List I) (g : Disk p.length) (hg : g ∈ ordered p.length) :
    ∃ f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X, Tracks C T g f ∧
      ∀ x, f x = act C p rfl (value T g) x := by
  have mem := ordered_le_twists hg
  clear hg
  let H : Subgroup (Disk p.length) := {
    carrier := {g | Regular T g ∧ ∃ f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X, Tracks C T g f ∧
      ∀ x, f x = act C p rfl (value T g) x}
    one_mem' := ⟨Regular.one T _,1,track_refl C T _ _,fun x => by
      rw [value_one,map_one]; rfl⟩
    mul_mem' := by
      rintro g h ⟨rg,f,hf,ef⟩ ⟨rh,u,hu,eu⟩
      refine ⟨rg.mul_mem T rh,f*u,hu.cat hf,fun x => ?_⟩
      rw [rg.mul,map_mul]
      change f (u x) = act C p rfl (value T g) (act C p rfl (value T h) x)
      rw [← eu,← ef]
    inv_mem' := by
      rintro g ⟨rg,f,hf,ef⟩
      refine ⟨rg.inv T,f⁻¹,hf.inv,fun x => ?_⟩
      apply f.injective
      have e : value T g*value T g⁻¹ = 1 := by rw [← rg.mul,mul_inv_cancel,value_one]
      have q : act C p rfl (value T g) (act C p rfl (value T g⁻¹) x) = x := by
        refine (LinearMap.congr_fun (map_mul (act C p rfl) (value T g) (value T g⁻¹)) x).symm.trans ?_
        rw [e,map_one]
        rfl
      rw [ef (act C p rfl (value T g⁻¹) x),q]
      exact f.apply_symm_apply x }
  have le : Subgroup.closure {g | ∃ l t, l+t ≤ p.length ∧ g = DiskBraids.twist p.length l t} ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨l,t,h,rfl⟩
    refine ⟨fun x => by rw [value_twist T hs h,braidRow_twist T hs h],?_⟩
    obtain ⟨f,hf,e⟩ := tracks_turn C T hs p rfl h
    exact ⟨f,hf,fun x => by rw [value_twist T hs h,e]⟩
  exact (le mem).2
end Values

theorem act_unit {X : Type u} [AddCommGroup X] [Module k X] (a : D →ₐ[k] Module.End k X) (c : Dˣ)
    (h : a (c : D) = 1) (z : ℤ) : a ((c^z : Dˣ) : D) = 1 := by
  have u : Units.map (a : D →* Module.End k X) c = 1 := Units.ext h
  have := congrArg Units.val (map_zpow (Units.map (a : D →* Module.End k X)) c z)
  rw [u,one_zpow] at this
  exact this

/-- Turns of the frames act trivially on labels on which the curl does. -/
theorem act_frames (c : Dˣ) (hC : ∀ i, (C i).act (c : D) = 1) (p : List I)
    (w : Torus.Wind (Fin p.length)) (x : (wordOf C p).X) :
    act C p rfl (frames k c p.length w) x = x := by
  induction p with
  | nil => exact LinearMap.congr_fun (map_one (act C ([] : List I) rfl)) x
  | cons i p ih =>
    change (C i).X ⊗[k] (wordOf C p).X at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul x y =>
      refine (act_cons C i p rfl rfl _ (frames k c p.length fun j => w j.succ) x y).trans ?_
      rw [ih,act_unit (C i).act c (hC i)]
      rfl

section Motions
variable (hs : Function.Involutive (antipode k (A := D))) {r : ℕ} (hr : T.curl^r = 1)

/-- §4.1. The coloured braid of an ordered motion acts through the element of the motion. -/
theorem liftLoop_motion (hC : ∀ i, (C i).act T.curl = 1) (p : List I) (b : ordered p.length)
    (w : Torus.Wind (Fin p.length)) (g : colored p) (hg : g.val = b.val) (x : (wordOf C p).X) :
    (liftLoop C T g).val x = act C p rfl (rho T hs hr p.length (QuotientGroup.mk' _ (b,w))) x := by
  obtain ⟨f,hf,e⟩ := tracks_value C T hs p b.val b.property
  have q := (liftLoop_track C T g)
  rw [hg] at q
  rw [q.unique hf,e,rho_mk]
  change _ = act C p rfl (value T b.val*frames k (curlUnit T hs) p.length w) x
  rw [map_mul]
  change _ = act C p rfl (value T b.val) (act C p rfl (frames k (curlUnit T hs) p.length w) x)
  rw [act_frames C (curlUnit T hs) hC]
end Motions
end LeanK6.PeriodMaps.Tensor
end
