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

public import LeanK6.Moduli.RootStacks.Atlases.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

namespace Room
variable {x y z : Room m r}
local notation "hm" => (Fact.out : 2 ≤ m)

def common (a : x.base ⟶ y.base) : standard x.mem ⟶ standard y.mem :=
  x.iso ≫ a ≫ Groupoid.inv y.iso

theorem common_code (a : x.base ⟶ y.base) : exchange (code x y a) = common a :=
  (Equiv.ofBijective _ (exchange_bijective x y)).apply_symm_apply _

def factor (x y : Room m r) (g : Gauge m r) (i : Index m) : ℂ :=
  rescale hm y.key x.key x.label.proj i * (weightAt hm y.key g i).val.val

def value (a : x.base ⟶ y.base) := turns m r (code x y a).val

theorem value_rot (a : x.base ⟶ y.base) : rotate (value a) y.label.proj = x.label.proj :=
  projects (code x y a)

theorem value_factor (a : x.base ⟶ y.base) (i : Index m) :
    factor x y (value a) i = (common a).scale i :=
  congrArg (fun f : standard x.mem ⟶ standard y.mem => f.scale i) (common_code a)

theorem value_iff (a : x.base ⟶ y.base) (g : Gauge m r) :
    value a = g ↔ rotate g y.label.proj = x.label.proj ∧ ∀ i, factor x y g i = (common a).scale i := by
  refine ⟨fun e => e ▸ ⟨value_rot a,value_factor a⟩,?_⟩
  rintro ⟨e,h⟩
  exact RootCurve.lift_unique hm x.mem y.mem (value_rot a) e
    (RootCurve.Arrow.ext fun i => (value_factor a i).trans (h i).symm)

theorem compatible (a : x.base ⟶ y.base) : x.label.proj ∈ y.key.vicinity :=
  belongs y.mem (value_rot a)

variable {Y : Type*} [TopologicalSpace Y] (u v : C(Y,Room m r))

theorem key_fixed (w : Y) : ∀ᶠ z in 𝓝 w, (u z).key = (u w).key :=
  (cont_key.comp u.continuous).continuousAt (isOpen_discrete {(show Label m from (u w).key)}
    |>.mem_nhds (Set.mem_singleton _))

theorem cont_factor (a : ∀ w, (u w).base ⟶ (v w).base) (g : Gauge m r) (i : Index m) :
    Continuous (fun w => factor (u w) (v w) g i) := by
  rw [continuous_iff_continuousAt]
  intro w
  have t := Labelled.isCoveringMap.continuous.comp (cont_label.comp u.continuous)
  have k := ((rescale_continuous hm (compatible (a w)) (u w).mem i).comp
    (f:=fun z => (u z).label.proj) (t.continuousAt (x:=w))).mul
    (continuousAt_const (y:=(weightAt hm (v w).key g i).val.val))
  apply k.congr
  filter_upwards [key_fixed u w,key_fixed v w] with z e d
  simp only [factor,e,d]
  rfl

variable (a : ∀ w, (u w).base ⟶ (v w).base)
    (ha : Continuous fun w => (⟨_,_,a w⟩ : Arrows m r))
include ha

theorem cont_common (i : Index m) : Continuous (fun w => (common (a w)).scale i) :=
  ((cont_iso i).comp u.continuous).mul (((cont_scale i).comp ha).mul
    (((cont_iso i).comp v.continuous).inv₀ (fun w => (v w).iso.ne i)))

theorem closed_value (g : Gauge m r) : IsClosed {w | value (a w) = g} := by
  simp only [value_iff,Set.ofPred_and,Set.ofPred_forall]
  have t := Labelled.isCoveringMap.continuous.comp (cont_label.comp u.continuous)
  have s := Labelled.isCoveringMap.continuous.comp (cont_label.comp v.continuous)
  exact (isClosed_eq ((continuous_const_smul g).comp s) t).inter
    (isClosed_iInter fun i => isClosed_eq (cont_factor u v a g i) (cont_common u v a ha i))

theorem local_value : IsLocallyConstant fun w => value (a w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  have e (g : Gauge m r) : ∀ᶠ z in 𝓝 w, value (a z) = g → g = value (a w) := by
    by_cases h : value (a w) = g
    · exact Eventually.of_forall fun _ _ => h.symm
    filter_upwards [(closed_value u v a ha g).isOpen_compl.mem_nhds h] with z hz
    exact fun k => False.elim (hz k)
  filter_upwards [eventually_all.mpr e] with z hz
  exact hz _ rfl

theorem local_code : IsLocallyConstant fun w => (code (u w) (v w) (a w)).val := by
  obtain ⟨t,⟨h,ht⟩,_⟩ := lift_family (cont_label.comp v.continuous)
    (cont_label.comp u.continuous) (local_value u v a ha) (fun w => value_rot (a w))
  have eq : (fun w => (code (u w) (v w) (a w)).val) = t := funext fun w =>
    Moduli.lift_unique (ht w).1.symm ((code (u w) (v w) (a w)).property.trans (ht w).2.symm)
  rwa [eq]

end Room

end LeanK6.Divisibility.RootSpace
end

