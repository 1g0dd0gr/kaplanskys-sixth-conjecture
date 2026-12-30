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

public import LeanK6.Moduli.Stacks.Uniformization.Coherence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

theorem mem_turn (x : A.Orb) (g : D.group (A.point x)) (u : D.E) :
    g.val u ∈ D.domain x ↔ u ∈ D.domain x := by
  rw [domain,mem_ball_zero_iff,LinearIsometryEquiv.norm_map,mem_ball_zero_iff]

def residual (p : o ⟶ x) : Subgroup (D.group (A.point x)) where
  carrier := {g | ∀ u ∈ D.domain x, D.axis p (g.val u) = D.axis p u}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh z hz
    exact (hg (h.val z) ((D.mem_turn x h z).mpr hz)).trans (hh z hz)
  inv_mem' := by
    intro g hg z hz
    have h := hg _ ((D.mem_turn x g⁻¹ z).mpr hz)
    change D.axis p (g.val (g.val.symm z)) = D.axis p (g.val.symm z) at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm

def rotations (p : o ⟶ x) : Rotations ℂ (D.axis p) (D.r (A.point x)) where
  G := D.residual p
  fin := Fintype.ofFinite _
  turn a := a.val.val
  unit _ := rfl
  mul _ _ _ := rfl
  faithful := fun _ _ h => Subtype.ext (Subtype.ext h)
  fixed a := a.property
  orbit u hu v hv e := by
    obtain ⟨T,h,fix⟩ := D.local_orbit hv hu e.symm
    exact ⟨⟨T,fix⟩,h.symm⟩

include D in
theorem stabilizer_finite (u : Sheet o) :
    {g : o ⟶ o | g • u = u}.Finite := by
  obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective u
  have := D.inertia (A.point x)
  refine (finite_range (fun f : A.point x ⟶ A.point x => p ≫ A.jump f ≫ inv p)).subset ?_
  intro g h
  obtain ⟨a,ha⟩ := (same_iff p (g ≫ p)).mp (Eq.symm h)
  refine ⟨a,?_⟩
  change p ≫ A.jump a ≫ inv p = g
  erw [← Category.assoc,ha,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

end Normal

end LeanK6.Divisibility.Uniformization
end

