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

public import LeanK6.Rigidity.OrderedConfigurations.Based

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.PeriodMaps.Sphere Cochain CategoryTheory
open LeanK6.Divisibility.Orbifold LeanK6.Divisibility.RootForms LeanK6.Divisibility.Moduli
open LeanK6.Divisibility.RootComparison.Etale.Clutching
open ColoredDisk ColoredDisk.FramedLifts

variable (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (r : ℕ) [NeZero r] (c : Disk p.length)

local notation "G" => orderedRoot p h y r
local notation "Γ" => FundamentalGroup (SphereSpace p h) (sphereBase p h y) ⧸
  SphericalChart.relations p r (framedSpherePush p h y)
local notation "ht" => Nat.le_sub_one_of_lt (a := 2) h

def stackGroup (x : complexSpace ht r) : (x ⟶ x) ≃* G :=
  (stackLoops ht x).trans (markingEquiv p h y r c)

section General
variable {r}
variable {V B : Type} [Group B] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (hm : 2 ≤ m) (e : Twisted m r ≃* B) (σ : B →* Module.End ℂ V)

def orderedClasses : H1 σ ≃ₗ[ℂ] (system hm (σ.comp e.toMonoidHom)).H :=
  (pullEquiv σ e).trans (classEquiv hm (σ.comp e.toMonoidHom) ((spheres r).exists_point m hm).some)

def stackClasses :
    H1 σ ≃ₗ[ℂ] ((system hm (σ.comp e.toMonoidHom)).pull (complexAt hm r).functor).H :=
  (orderedClasses hm e σ).trans
    ((system hm (σ.comp e.toMonoidHom)).classEquivalence (complexAt hm r))

def loopClasses (x : complexSpace hm r) :
    (complexSystem hm (σ.comp e.toMonoidHom)).H →ₗ[ℂ]
      H1 (σ.comp ((stackLoops hm x).trans e).toMonoidHom) :=
  (Canonical.mapH _ _ (stackFrame hm (σ.comp e.toMonoidHom) x).toLinearMap
    (stack_action hm (σ.comp e.toMonoidHom) x)).comp
      ((complexSystem hm (σ.comp e.toMonoidHom)).loopH x)

theorem stack_loop (x : complexSpace hm r) (a : H1 σ) :
    loopClasses hm e σ x (stackClasses hm e σ a) =
      pullEquiv σ ((stackLoops hm x).trans e) a := by
  refine (stack_pull hm (σ.comp e.toMonoidHom) x (Cochain.restrict σ e.toMonoidHom a)).trans ?_
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

variable {B' : Type} [Group B'] (K : Subgroup B') (φ : Twisted m r ≃* K)
  (τ : B' →* Module.End ℂ V)

theorem pull_factor (a : H1 τ) :
    orderedPull hm τ (K.subtype.comp φ.toMonoidHom) a =
      orderedClasses hm φ (τ.comp K.subtype) (Cochain.restrict τ K.subtype a) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

theorem stack_factor (a : H1 τ) :
    (system hm (τ.comp (K.subtype.comp φ.toMonoidHom))).pullH (complexAt hm r).functor
      (orderedPull hm τ (K.subtype.comp φ.toMonoidHom) a) =
      stackClasses hm φ (τ.comp K.subtype) (Cochain.restrict τ K.subtype a) :=
  congrArg ((system hm (τ.comp (K.subtype.comp φ.toMonoidHom))).pullH
    (complexAt hm r).functor) (pull_factor hm K φ τ a)

end General

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def markingClasses (σ : G →* Module.End ℂ V) :
    H1 σ ≃ₗ[ℂ] (complexSystem ht (σ.comp (markingEquiv p h y r c).toMonoidHom)).H :=
  stackClasses ht (markingEquiv p h y r c) σ

theorem marking_loop (σ : G →* Module.End ℂ V) (x : complexSpace ht r) (a : H1 σ) :
    loopClasses ht (markingEquiv p h y r c) σ x (markingClasses p h y r c σ a) =
      pullEquiv σ (stackGroup p h y r c x) a :=
  stack_loop ht (markingEquiv p h y r c) σ x a

theorem marking_zero (τ : Γ →* Module.End ℂ V) (a : H1 τ) :
    orderedPull ht τ (SphericalChart.marking p h y r c) a = 0 ↔ a = 0 := by
  have := ordered_finite p h y r
  obtain ⟨q⟩ := (spheres r).exists_point _ ht
  let x := (complexAt ht r).inverse.obj (rootPoint q.proj)
  let σ := τ.comp (G).subtype
  refine ⟨fun k => ?_, fun k => by rw [k,map_zero]⟩
  apply (restriction_finite τ (G) a).mp
  apply (map_eq_zero_iff _ (pullEquiv σ (stackGroup p h y r c x)).injective).mp
  rw [← marking_loop]
  have h₀ : markingClasses p h y r c σ (Cochain.restrict τ (G).subtype a) = 0 := by
    refine (stack_factor ht (G) (markingEquiv p h y r c) τ a).symm.trans ?_
    exact (congrArg ((system ht (τ.comp (SphericalChart.marking p h y r c))).pullH
      (complexAt ht r).functor) k).trans (map_zero _)
  rw [h₀,map_zero]

end LeanK6.Divisibility.Ordered
end
