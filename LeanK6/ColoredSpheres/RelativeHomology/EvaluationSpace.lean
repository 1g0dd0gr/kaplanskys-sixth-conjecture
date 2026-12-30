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

public import LeanK6.ColoredSpheres.RelativeHomology.Coefficients

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Agreement of germ differences and vanishing of germs each define a subspace of test
vectors. Thus it suffices to check these conditions on a spanning family of leaf
blocks.
-/
noncomputable section
open Module
namespace LeanK6.PeriodMaps.Atlas
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {i j : Type*} {V W M : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup M] [Module k M]
  (D : Form X (V →ₗ[k] k) i) (E : Form Y (W →ₗ[k] k) j)
  (a : M →ₗ[k] V) (b : M →ₗ[k] W)
  {x x' : X} {y y' : Y} (p : Path x x') (q : Path y y')

def value (k : Type u) [Field k] (x : V) [Module k V] :
    (V →ₗ[k] k) →+ k where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

def matchesOn : Submodule k M where
  carrier := {z | Form.Compare D E (value k (a z)) (value k (b z)) p q}
  zero_mem' := by
    intro t i j hi hj
    apply Filter.Eventually.of_forall
    intro s
    simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_zero]
  add_mem' := by
    intro z w hz hw t i j hi hj
    filter_upwards [hz t i j hi hj,hw t i j hi hj] with s hs ht
    simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add] at hs ht ⊢
    rw [hs,ht]
  smul_mem' := by
    intro d z hz t i j hi hj
    filter_upwards [hz t i j hi hj] with s hs
    simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul] at hs ⊢
    rw [hs]

def zeroOn : Submodule k V where
  carrier := {z | Form.ZeroAlong D (value k z) p}
  zero_mem' := by
    intro t i hi
    apply Filter.Eventually.of_forall
    intro s
    exact map_zero ((D.g i (p s)).toAdd - (D.g i (p t)).toAdd)
  add_mem' := by
    intro z w hz hw t i hi
    filter_upwards [hz t i hi,hw t i hi] with s hs ht
    simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add] at hs ht ⊢
    rw [hs,ht,add_zero]
  smul_mem' := by
    intro d z hz t i hi
    filter_upwards [hz t i hi] with s hs
    simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul] at hs ⊢
    rw [hs,smul_zero]

end LeanK6.PeriodMaps.Atlas

