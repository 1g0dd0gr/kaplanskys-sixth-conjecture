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

public import LeanK6.Rigidity.Pentagon.Transitions
public import LeanK6.Moduli.RootStacks.Atlases.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open RootSpace
variable [Fact (2 ≤ m)] {x : Stable m r} {C D E : Tree m}
local notation "hm" => (Fact.out : 2 ≤ m)

def normalized (a : x ∈ C.vicinity) : RootCurve m r where
  tree := C
  base := forget x
  mem := Tree.mem_locus.mpr a
  coeff k := Units.mk0 (correction hm C r k ^ r) (pow_ne_zero _ (correction_ne _ _ _ _))
  sectionVal := smoothing hm C x
  power k := by
    change correction hm C r k ^ r * (localRoot C x k / correction hm C r k)^r = _
    rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero r (correction_ne _ _ _ _)),local_power a]

def normalization (a : x ∈ C.vicinity) : standard a ⟶ normalized a where
  eq := rfl
  scale := correction hm C r
  ne := correction_ne hm C r
  linear k := by
    change 1 * correction hm C r k ^ r = changeAt hm C C (forget x) k * correction hm C r k ^ r
    rw [change_self hm C (Tree.mem_locus.mpr a)]
  sections k := mul_div_cancel₀ _ (correction_ne _ _ _ _)

def room (p : Labelled m r) (a : p.proj ∈ C.vicinity) : Room m r :=
  ⟨normalized a,p,C,a,normalization a⟩

theorem room_continuous {Y : Type*} [TopologicalSpace Y] {p : Y → Labelled m r}
    (h : Continuous p) (a : ∀ t, (p t).proj ∈ C.vicinity) :
    Continuous fun t => room (p t) (a t) := by
  have c := Labelled.isCoveringMap.continuous.comp h
  refine Room.continuous _ ?_ h continuous_const (fun _ => continuous_const)
  let F : RootCurve.Family m r Y :=
    { atPoint := fun t => normalized (a t)
      tree := C
      fixed := fun _ => rfl
      base := Moduli.quotient.continuous.comp c
      coeff := fun _ => continuous_const
      sections := fun k => continuous_iff_continuousAt.mpr fun t =>
        (smoothing_continuous hm (a t) k).comp (f := fun y => (p y).proj) c.continuousAt }
  exact family_cont F

variable {p : Labelled m r} (a : p.proj ∈ C.vicinity) (b : p.proj ∈ D.vicinity)

def identityLabel : Room.From (room p a) (room p b) := ⟨1,one_smul _ _⟩

theorem transfer_value (k : Index m) :
    (Room.transfer (identityLabel a b)).scale k = transition hm D C p.proj k := by
  change (correction hm C r k)⁻¹ *
    ((rescale hm D C p.proj k * (weightAt hm D (turns m r 1) k).val.val) *
      correction hm D r k) = _
  rw [map_one,weight_one]
  change (correction hm C r k)⁻¹ *
    ((rescale hm D C p.proj k * 1) * correction hm D r k) = _
  rw [mul_one,transition,div_eq_mul_inv]
  ac_rfl

theorem transfer_positive (hp : p.proj ∈ chamber m r) (k : Index m) :
    Pos ((Room.transfer (identityLabel a b)).scale k) := by
  rw [transfer_value]
  exact transition_pos hm b a hp k

theorem unique_comparison (hp : p.proj ∈ chamber m r) :
    ∃! g : (room p a).base ⟶ (room p b).base, ∀ k, Pos (g.scale k) := by
  let f := Room.transfer (identityLabel a b)
  refine ⟨f,transfer_positive a b hp,fun g hg => ?_⟩
  refine RootCurve.Arrow.ext fun k => (hg k).unique (r := r) (transfer_positive a b hp k) ?_
  exact mul_left_cancel₀ ((room p a).base.coeff k).ne_zero
    ((g.linear k).trans (f.linear k).symm)

def comparison (hp : p.proj ∈ chamber m r) : (room p a).base ⟶ (room p b).base :=
  Classical.choose (unique_comparison a b hp).exists

theorem comparison_positive (hp : p.proj ∈ chamber m r) (k : Index m) :
    Pos ((comparison a b hp).scale k) :=
  Classical.choose_spec (unique_comparison a b hp).exists k

theorem comparison_eq (hp : p.proj ∈ chamber m r) :
    comparison a b hp = Room.transfer (identityLabel a b) :=
  (unique_comparison a b hp).unique (comparison_positive a b hp) (transfer_positive a b hp)

theorem comparison_scale (hp : p.proj ∈ chamber m r) (k : Index m) :
    (comparison a b hp).scale k = transition hm D C p.proj k := by
  rw [comparison_eq,transfer_value]

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
