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

public import LeanK6.Rigidity.Pentagon.Positions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

namespace Ordered

def unitRatio (p : Triple m) (x : ↥(chamber m r)) : I := (at_ratio x p).choose

theorem ratio_continuous (p : Triple m) :
    Continuous (unitRatio (r:=r) p) := by
  apply (coord_embed r).continuous_iff.mpr
  have e : (fun t : I => coord r t) ∘ (unitRatio p) =
      (fun x => coords m r x p) := funext fun x => (at_ratio x p).choose_spec.symm
  rw [e]
  exact (continuous_apply p).comp (coords_embedding m r).isEmbedding.continuous

theorem ratio_represented (p : Triple m) (x : Config m) :
    (unitRatio p (represented r x)).val = fraction x p :=
  coord_inj (unitRatio p (represented r x)).property.1 (range_fraction x p).1
    ((at_ratio _ _).choose_spec.symm.trans (coordinates x p))

variable [Fact (2 ≤ m)]

theorem position_relation (p : Triple m) (x : ↥(chamber m r)) :
    pos x p.val.2.1 - pos x p.val.1 = (unitRatio p x).val * (pos x p.val.2.2 - pos x p.val.1) := by
  refine isClosed_property (dense_represented m r) (p:=fun x => pos x p.val.2.1 - pos x p.val.1 =
    (unitRatio p x).val * (pos x p.val.2.2 - pos x p.val.1))
    (isClosed_eq ((continuous_pos _).sub (continuous_pos _))
      ((continuous_subtypeVal.comp (ratio_continuous p)).mul
        ((continuous_pos _).sub (continuous_pos _)))) ?_ x
  intro y
  rw [ratio_represented,pos_represented,pos_represented,pos_represented,
    ← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  rw [fraction,← mul_div_assoc,div_mul_cancel₀ _ (denominator y p).ne']

theorem recover (x : Open m r) :
    represented r ⟨pos x.val,pos_strict x⟩ = x.val := by
  apply (coords_embedding m r).isEmbedding.injective
  funext p
  have e : coords m r x.val p = coord r (unitRatio p x.val).val := (at_ratio x.val p).choose_spec
  rw [coordinates,e]
  apply congrArg (coord r)
  exact (div_eq_iff (denominator ⟨pos x.val,pos_strict x⟩ p).ne').mpr (position_relation p x.val)

theorem smooth_iff (x : ↥(chamber m r)) :
    x.val ∈ Set.range Roots.toStable ↔ ∃ y : Config m, represented r y = x := by
  constructor
  · intro h
    exact ⟨_,recover ⟨x,h⟩⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

end Ordered

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
