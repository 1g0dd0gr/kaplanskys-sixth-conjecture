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

public import LeanK6.Rigidity.OrderedConfigurations.Kernel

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

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open ColoredDisk ColoredDisk.FramedLifts Latitude

variable {α : Type} (p : List α)

theorem motion_injective : Function.Injective (motionLift p) := by
  rintro ⟨b,z⟩ ⟨c,t⟩ h
  have e := (braid_wind_injective p) (a₁:=(orderedIn p b,z)) (a₂:=(orderedIn p c,t)) h
  have v := congrArg Subtype.val (congrArg Prod.fst e)
  have w := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext v) w

theorem motion_wind (x : Motion p.length) (z : Torus.Wind (Fin p.length)) :
    Commute (motionLift p x) (FramedLifts.wind p z) := by
  obtain ⟨b,w⟩ := x
  rw [motionLift_mk]
  exact (ordered_wind p b z).mul_left ((Commute.all w z).map _)

theorem motion_braid (g : colored p) (x : Motion p.length) :
    motionLift p (conjMotion g.val x) = braid p g * motionLift p x * (braid p g)⁻¹ := by
  obtain ⟨b,z⟩ := x
  have c : orderedIn p (conjPure g.val b) = g * orderedIn p b * g⁻¹ := Subtype.ext rfl
  change motionLift p (conjPure g.val b,moveFrames g.val z) = _
  rw [motionLift_mk,motionLift_mk,c,map_mul,map_mul,map_inv]
  have a := braid_wind_positions p g z
  rw [← mul_assoc]
  symm
  calc
    _ = (braid p g * braid p (orderedIn p b)) * (braid p g)⁻¹ *
        (braid p g * FramedLifts.wind p z) * (braid p g)⁻¹ := by group
    _ = _ := by rw [a]; group

def hidden (r : ℕ) : Subgroup (FramedLifts.Γ p) := (ignored p.length r).map (motionLift p)

instance hidden_normal (r : ℕ) : (hidden p r).Normal where
  conj_mem := by
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨b,z,rfl⟩ := braid_wind p g
    refine ⟨_,ignored_conj b.val hx,?_⟩
    rw [motion_braid,mul_inv_rev,mul_assoc _ (FramedLifts.wind p z),
      (motion_wind p x z).symm.eq]
    group

theorem hidden_turn {g : FramedLifts.Γ p} (h : g ∈ allTurns p) : g ^ r ∈ hidden p r := by
  rcases h with ⟨b,⟨u,l,t,ht,e⟩,rfl⟩|⟨i,rfl⟩
  · let a : ordered p.length := ⟨b.val,by
      rw [e]
      simpa only [inv_inv] using
        (orderedNormal (m:=p.length)).conj_mem _ (twist_pure p.length l t) u⁻¹⟩
    have h : (a,1) ∈ turning p.length := Or.inl ⟨a,⟨u⁻¹,l,t,ht,by rw [inv_inv]; exact e⟩,rfl⟩
    have e' : orderedIn p a = b := Subtype.ext rfl
    refine ⟨_,ignored_power h,?_⟩
    rw [map_pow,motionLift_mk,e',map_one,mul_one]
  · have h : (1,Torus.axis i) ∈ turning p.length := Or.inr ⟨i,rfl⟩
    refine ⟨_,ignored_power h,?_⟩
    rw [map_pow,motionLift_mk,map_one,map_one,one_mul]
    rfl

theorem hidden_powers : OrderedPowers.colored (tested p) r ≤ hidden p r := by
  rw [same_relations]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g,h,rfl⟩
  exact hidden_turn p h

end LeanK6.Divisibility.Ordered
end

