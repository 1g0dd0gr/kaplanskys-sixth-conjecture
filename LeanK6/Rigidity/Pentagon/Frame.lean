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

public import LeanK6.Moduli.MarkedSpheres.Twists
public import LeanK6.Moduli.MarkedSpheres.Ordered
public import LeanK6.Rigidity.BoundaryForms.Band

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.ColoredSpheres.Braid
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli
open scoped Classical

variable {r : ℕ} [NeZero r]

def powers {A : Type} [Group A] (u : A) : Multiplicative ℤ →* A where
  toFun k := u ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' k l := zpow_add _ k.toAdd l.toAdd

theorem powers_onto (r : ℕ) [NeZero r] : Function.Surjective (powers (generator r)) := by
  intro z
  obtain ⟨k,hk⟩ := Moduli.generated z
  exact ⟨Multiplicative.ofAdd k,hk⟩

def value (a : Gauge 3 r) : Phase r →* Gauge 3 r :=
  MonoidHom.liftOfSurjective _ (powers_onto r) ⟨powers a,by
    intro k h
    have v : turn r ^ (2*k.toAdd) = 1 := by
      rw [zpow_mul]
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp h)
    obtain ⟨z,hz⟩ := turn_kernel k.toAdd v
    change a ^ k.toAdd = 1
    rw [hz,zpow_mul,zpow_natCast,gauge_pow,one_zpow]⟩

theorem value_generator (a : Gauge 3 r) : value a (generator r) = a := by
  have h : value a (powers (generator r) (Multiplicative.ofAdd 1)) =
      powers a (Multiplicative.ofAdd 1) := by
    unfold value
    rw [MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]
  change value a (generator r ^ (1 : ℤ)) = a ^ (1 : ℤ) at h
  rwa [zpow_one,zpow_one] at h

def component (r : ℕ) (i j : Fin 3) : Gauge 3 r →* Phase r where
  toFun z := z.val i j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem component_turns (i j : Fin 3) (g : Twisted 3 r) :
    component r i j (turns 3 r g) = phase r i j g := rfl

def expand (f : Twisted 3 r →* Gauge 3 r) : Gauge 3 r →* Gauge 3 r :=
  let A := (component r 0 0)⁻¹
  let B := (component r 1 1)⁻¹
  let C := (component r 2 2)⁻¹
  let U := component r 0 1
  let V := component r 1 2
  let W := component r 0 2
  (value (f (geo r 3 0 1))).comp (A / U) *
  (value (f (geo r 3 1 2))).comp (B / U / V * W) *
  (value (f (geo r 3 2 3))).comp (C / V) *
  (value (f (geo r 3 0 2))).comp (U / W) *
  (value (f (geo r 3 1 3))).comp (V / W) *
  (value (f (geo r 3 0 3))).comp W

theorem expand_comp (f : Twisted 3 r →* Gauge 3 r) :
    (expand f).comp (turns 3 r) = f := by
  apply hom_ext
  intro a b hab hb
  have k : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 3 ∨ a = 0 ∧ b = 2 ∨
      a = 1 ∧ b = 3 ∨ a = 0 ∧ b = 3 := by omega
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [expand,component_turns,diagonal_geo,
      edge_geo hab hb (show (0:Fin 3) ≠ 1 by decide),
      edge_geo hab hb (show (0:Fin 3) ≠ 2 by decide),
      edge_geo hab hb (show (1:Fin 3) ≠ 2 by decide),value_generator]

def turnGauge (r : ℕ) [NeZero r] : Gauge 3 r →* Gauge 3 r :=
  expand ((turns 3 r).comp (turnFour r))

theorem turnGauge_turns (g : Twisted 3 r) :
    turnGauge r (turns 3 r g) = turns 3 r (turnFour r g) :=
  DFunLike.congr_fun (expand_comp ((turns 3 r).comp (turnFour r))) g

end LeanK6.Divisibility.RootForms.Refinement
end
