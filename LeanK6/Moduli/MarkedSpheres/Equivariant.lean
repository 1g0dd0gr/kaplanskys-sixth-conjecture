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

public import LeanK6.Moduli.MarkedSpheres.RootChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {x : Stable m r} {C : Tree m}

def Tree.includeFlags (C : Tree m) (r : ℕ) [NeZero r] (hm : 2 ≤ m) : C.Flags r →* Gauge m r :=
  (C.install r).comp (C.roots r hm).symm.toMonoidHom

theorem Tree.include_injective (hm : 2 ≤ m) :
    Function.Injective (C.includeFlags r hm) :=
  install_injective.comp (C.roots r hm).symm.injective

namespace Chart
variable (c : Chart C x) (hm : 2 ≤ m)

def act (a : C.Flags r) (q : c.space) : c.space :=
  ⟨(q.val.1,fun V => (a.2 V).val.val * q.val.2 V),q.property.1,fun V => by
    dsimp only
    rw [mul_pow,(mem_rootsOfUnity' _ _).mp (a.2 V).property,one_mul]
    exact q.property.2 V⟩

@[instance_reducible] def action : MulAction (C.Flags r) c.space where
  smul := c.act
  one_smul _ := Subtype.ext (Prod.ext rfl (funext fun _ => one_mul _))
  mul_smul a b q := Subtype.ext (Prod.ext rfl (funext fun V =>
    mul_assoc (a.2 V).val.val (b.2 V).val.val (q.val.2 V)))

def model : Cover := @Cover.mk (C.Flags r) _ c.space c.action

instance model_top : TopologicalSpace c.model.space := inferInstanceAs (TopologicalSpace c.space)

theorem act_continuous (a : C.Flags r) : Continuous (c.act a) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun q : c.space => (q.val.1,fun V => (a.2 V).val.val * q.val.2 V))
  refine continuous_subtypeVal.fst.prodMk (continuous_pi fun V => ?_)
  exact continuous_const.mul ((continuous_apply V).comp continuous_subtypeVal.snd)

instance constant_smul : ContinuousConstSMul c.model.group c.model.space :=
  ⟨c.act_continuous⟩

include c in
theorem include_fix (a : C.Flags r) : rotate (C.includeFlags r hm a) x = x :=
  fix_of_constant c.represents (Tree.install_constant ((C.roots r hm).symm a))

include c in
theorem include_onto (g : Gauge m r) (fix : rotate g x = x) :
    ∃ a, C.includeFlags r hm a = g := by
  obtain ⟨w,rfl⟩ := Tree.install_onto (constant_phase c.represents fix)
  exact ⟨C.roots r hm w,congrArg (C.install r) ((C.roots r hm).symm_apply_apply w)⟩

def enter (p : c.space) : Stable m r := ((c.homeomorph hm).symm p).val

theorem entered (y : c.U) : c.enter hm (c.read y) = y.val :=
  congrArg Subtype.val ((c.homeomorph hm).symm_apply_apply y)

theorem enter_mem (p : c.space) : c.enter hm p ∈ c.U := ((c.homeomorph hm).symm p).property

theorem enter_injective : Function.Injective (c.enter hm) :=
  Subtype.val_injective.comp (c.homeomorph hm).symm.injective

theorem enter_read (a : C.Flags r) (y : c.U) :
    c.enter hm (c.act a (c.read y)) = rotate (C.includeFlags r hm a) y.val := by
  let z : c.U := ⟨_,c.stable _ (c.include_fix hm a) _ y.property⟩
  have e : c.act a (c.read y) = c.read z := by
    apply Subtype.ext
    refine Prod.ext (same_curve.mpr (project_rotate _ _).symm) ?_
    change _ = C.parameters (rotate (C.install r ((C.roots r hm).symm a)) y.val)
    funext V
    rw [Tree.parameters_action hm (c.small (c.sub y.property)),MulEquiv.apply_symm_apply]
    rfl
  rw [e,c.entered]

theorem enter_act (a : C.Flags r) (p : c.space) :
    c.enter hm (c.act a p) = rotate (C.includeFlags r hm a) (c.enter hm p) := by
  obtain ⟨y,rfl⟩ := c.read_surjective hm p
  rw [c.enter_read,c.entered]

def inclusion : Cover.Map c.model (rooted m r) where
  hom := C.includeFlags r hm
  map := c.enter hm
  equiv := c.enter_act hm

theorem enter_continuous : Continuous (c.enter hm) :=
  continuous_subtypeVal.comp (c.homeomorph hm).symm.continuous

end Chart

end LeanK6.Divisibility.Moduli
end
