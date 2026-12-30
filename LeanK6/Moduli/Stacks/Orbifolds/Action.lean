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

public import LeanK6.Moduli.Stacks.Orbifolds.Descent
public import LeanK6.Moduli.Stacks.Orbifolds.Presentation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic

namespace Action

structure Chart (A : Cover) where
  val : A.space

variable (A : Cover)

instance arrows : Groupoid.{0} (Chart A) where
  Hom x y := {g : A.group // g • y.val = x.val}
  id x := ⟨1,one_smul _ _⟩
  comp g h := ⟨g.val * h.val,by rw [mul_smul,h.property,g.property]⟩
  id_comp g := Subtype.ext (one_mul _)
  comp_id g := Subtype.ext (mul_one _)
  assoc g h i := Subtype.ext (mul_assoc _ _ _)
  inv g := ⟨g.val⁻¹,(congrArg (g.val⁻¹ • ·) g.property.symm).trans (inv_smul_smul _ _)⟩
  inv_comp g := Subtype.ext (inv_mul_cancel _)
  comp_inv g := Subtype.ext (mul_inv_cancel _)

def shift (g : A.group) (x : Chart A) : Chart A := ⟨g • x.val⟩

def arrow (g : A.group) (x : Chart A) : shift A g x ⟶ x := ⟨g,rfl⟩

def coordinate (g : A.group) (x : Chart A) : Arrow (Chart A) := ⟨_,_,arrow A g x⟩

variable [TopologicalSpace A.space]

instance chartTopology : TopologicalSpace (Chart A) :=
  TopologicalSpace.induced Chart.val inferInstance

def chartHomeo : Chart A ≃ₜ A.space where
  toFun := Chart.val
  invFun := Chart.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance chartConnected [SimplyConnectedSpace A.space] : SimplyConnectedSpace (Chart A) :=
  (chartHomeo A).toHomotopyEquiv.simplyConnectedSpace

local instance labelTopology : TopologicalSpace A.group := ⊥
local instance labelDiscrete : DiscreteTopology A.group := ⟨rfl⟩

def coordinates (g : Arrow (Chart A)) : Chart A × Chart A × A.group :=
  (g.src,g.tgt,g.hom.val)

instance arrowTopology : TopologicalSpace (Arrow (Chart A)) :=
  TopologicalSpace.induced (coordinates A) inferInstance

theorem coordinates_continuous : Continuous (coordinates A) := continuous_induced_dom

def atlas : Atlas where
  Obj := Chart A
  source := (coordinates_continuous A).fst
  target := (coordinates_continuous A).snd.fst
  unit := continuous_induced_rng.mpr (continuous_id.prodMk (continuous_id.prodMk continuous_const))

theorem deck_constant {g h : Arrow (Chart A)} (p : Path g h) : g.hom.val = h.hom.val := by
  have e := ((coordinates_continuous A).snd.snd.comp p.continuous).isConst_of_preconnectedSpace 0 1
  let ℓ := fun k : Arrow (Chart A) => (coordinates A k).2.2
  exact (congrArg ℓ p.source).symm.trans (e.trans (congrArg ℓ p.target))

def data : (atlas A).Descent (Point A) where
  obj x := ⟨(show Chart A from x).val⟩
  segment _ := (1 : A.group)
  jump g := g.val
  segment_refl _ := rfl
  segment_trans _ _ := (one_mul (1 : A.group)).symm
  jump_id _ := rfl
  jump_comp _ _ := rfl
  square {g h} p := by
    change (1 : A.group) * h.hom.val = g.hom.val * 1
    rw [one_mul,mul_one,deck_constant A p]

def labels : (atlas A).Orb ⥤ Point A := (data A).functor

theorem label_segment {x y : Chart A} (p : Path.Homotopic.Quotient x y) :
    Point.label ((labels A).map ((atlas A).segment p)) = 1 :=
  (data A).map_segment p

theorem label_jump {x y : Chart A} (g : x ⟶ y) :
    Point.label ((labels A).map ((atlas A).jump g)) = g.val :=
  (data A).map_jump g

theorem label_comp {x y z : (atlas A).Orb} (p : x ⟶ y) (q : y ⟶ z) :
    Point.label ((labels A).map (p ≫ q)) =
      Point.label ((labels A).map p) * Point.label ((labels A).map q) :=
  (labels A).map_comp p q

theorem inertia_injective (x : Chart A) :
    Function.Injective ((atlas A).inertia x) := by
  intro g h e
  apply Subtype.ext
  exact (label_jump A g).symm.trans ((congrArg (fun p : (atlas A).vertex x ⟶ (atlas A).vertex x =>
    Point.label ((labels A).map p)) e).trans (label_jump A h))

variable [ContinuousConstSMul A.group A.space]

theorem shift_continuous (g : A.group) : Continuous (shift A g) :=
  continuous_induced_rng.mpr ((continuous_const_smul g).comp (chartHomeo A).continuous)

theorem coordinate_continuous (g : A.group) : Continuous (coordinate A g) :=
  continuous_induced_rng.mpr
    ((shift_continuous A g).prodMk (continuous_id.prodMk (continuous_const (y := g))))

end Action

end LeanK6.Divisibility.Orbifold
end
