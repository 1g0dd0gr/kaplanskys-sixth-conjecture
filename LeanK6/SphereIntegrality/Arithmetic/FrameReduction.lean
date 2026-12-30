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

public import LeanK6.SphereIntegrality.Arithmetic.AffineAction
public import LeanK6.Rigidity.FramedBraids.Action

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Framed monodromy of the lifted affine action

A peripheral period has a fixed point on each of the tested cyclic
subgroups. Passing to the linear extension by one coordinate therefore
preserves the power relations. A frame with scalar monodromy acts
trivially on the trace-free adjoint and hence also on this extension.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open LeanK6.ColoredSpheres.Braid
open ColoredDisk ColoredDisk.FramedLifts
open Constituent Crossing
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000

variable {α G K V : Type*} (p : List α) [Group G] [Field K]
    [AddCommGroup V] [Module K V] (f : Γ p →* G) (P : Period K G V)
    (hz : Cochain.cls P ∈ Cochain.localKernel P.T
      (axes (fun _ : ↥(f '' tested p) => 1) (meridian (f '' tested p))))

def liftBraid : DiskBraids.colored p →* Module.End K (V × K) :=
  (upper P).comp (f.comp (braid p))

include hz

theorem liftBraid_power {r : ℕ} (power : ∀ t ∈ f '' tested p, P.T (t^r) = 1)
    (b : DiskBraids.colored p) (hb : b ∈ DiskBraids.turns p) : (liftBraid p f P b)^r = 1 := by
  let L := (action P).comp f
  have bound : OrderedPowers.colored (allTurns p) r ≤ L.ker := by
    rw [← same_relations p r]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t,ht,rfl⟩
    change t ^ r ∈ L.ker
    rw [MonoidHom.mem_ker,map_pow]
    exact action_power P hz (Set.mem_image_of_mem f ht) r (power _ (Set.mem_image_of_mem f ht))
  have e : L (braid p b ^ r) = 1 := MonoidHom.mem_ker.mp
    (bound (OrderedPowers.relation (allTurns p) r (Or.inl ⟨b,hb,rfl⟩)))
  rw [← map_pow]
  have t : (upper P) (f (braid p b ^ r)) = 1 :=
    congrArg LinearEquiv.toLinearMap e
  rw [← map_pow (braid p)] at t
  exact t

theorem liftBraid_framed (mark_trivial : ∀ i, P.T (f (mark p i)) = 1) (g : Γ p) :
    upper P (f g) = framedAction p (fun _ => (1 : Kˣ)) (liftBraid p f P) g := by
  let L := (action P).comp f
  have vanish (i) : mark p i ^ 1 ∈ L.ker := by
    have ht : mark p i ∈ tested p := Or.inr (Set.mem_range_self i)
    rw [MonoidHom.mem_ker,map_pow]
    exact action_power P hz (Set.mem_image_of_mem f ht) 1 (by rw [pow_one,mark_trivial])
  obtain ⟨b,z,rfl⟩ := braid_wind p g
  have hz' : L (wind p z) = 1 := by
    rw [← MonoidHom.mem_ker]
    simpa only [pow_one] using wind_power p 1 vanish z
  have ez : upper P (f (wind p z)) = 1 := congrArg LinearEquiv.toLinearMap hz'
  have scalar : windingScalar p (fun _ => (1 : Kˣ)) z = 1 := by
    change (∏ i, (1 : Kˣ) ^ (z i).toAdd) = 1
    simp
  rw [map_mul,map_mul,ez,mul_one,framedAction_pair,scalar,Units.val_one,one_smul]
  rfl

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
