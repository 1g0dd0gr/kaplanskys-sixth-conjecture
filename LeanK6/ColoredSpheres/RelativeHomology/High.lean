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

public import LeanK6.ColoredSpheres.RelativeHomology.BarFaces
public import LeanK6.ColoredSpheres.RelativeHomology.Central

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
On cycles in the bar resolution, the condition in high degrees is
equivalent to the linear condition used in §4.
-/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable (k : Type u) (B : Type v) [Field k] [Ring B] [Algebra k B]
variable (R : Type v) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]

def Covered (x : Chains k B 3) : Prop :=
  ∃ y : Relative₃ k B R, x - tens k B (insertion k R B 4) y ∈
    range (tens k B (differential k B 4))

theorem cycle_iff (z : Payload k B 3) :
    b₃ k B z = 0 ↔ tens k B (differential k B 3) (pack k B 2 z) = 0 := by
  change unpack k B 1 (boundary k B 2 (pack k B 2 z)) = 0 ↔
    boundary k B 2 (pack k B 2 z) = 0
  exact (unpack k B 1).map_eq_zero_iff

theorem boundary_pack (x : Chains k B 4) :
    b₄ k B (unpack k B 3 x) = unpack k B 2 (tens k B (differential k B 4) x) := by
  change unpack k B 2 (boundary k B 3 ((unpack k B 3).symm (unpack k B 3 x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem covered_iff (z : Payload k B 3) :
    Covered k B R (pack k B 2 z) ↔
      z ∈ centralTensors k B R ⊔ range (b₄ k B) := by
  rw [← insert₃_range, Submodule.mem_sup]
  constructor
  · rintro ⟨y,x,hx⟩
    refine ⟨insert₃ k B R y,⟨y,rfl⟩,b₄ k B (unpack k B 3 x),⟨_,rfl⟩,?_⟩
    rw [boundary_pack,hx,map_sub]
    change insert₃ k B R y + (unpack k B 2 ((unpack k B 2).symm z) - insert₃ k B R y) = z
    rw [LinearEquiv.apply_symm_apply,add_sub_cancel]
  · rintro ⟨_,⟨y,rfl⟩,_,⟨x,rfl⟩,rfl⟩
    refine ⟨y,pack k B 3 x,?_⟩
    apply (unpack k B 2).injective
    rw [map_sub]
    change b₄ k B x = unpack k B 2 ((unpack k B 2).symm (insert₃ k B R y + b₄ k B x)) -
      insert₃ k B R y
    rw [LinearEquiv.apply_symm_apply,add_sub_cancel_left]

theorem controls (D : Submodule k (Payload k B 3))
    (h : ∀ z ∈ D, tens k B (differential k B 3) (pack k B 2 z) = 0 →
      Covered k B R (pack k B 2 z)) :
    D ⊓ ker (b₃ k B) ≤ centralTensors k B R ⊔ range (b₄ k B) := by
  intro z hz
  exact (covered_iff k B R z).mp (h z hz.1 ((cycle_iff k B z).mp (mem_ker.mp hz.2)))

end LeanK6.PeriodMaps.Unpack

