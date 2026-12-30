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

public import LeanK6.Moduli.Stacks.Orbifolds.Action
public import LeanK6.Moduli.Stacks.Orbifolds.Refinement
public import Mathlib.Topology.LocallyConstant.Basic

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

attribute [local instance] labelTopology labelDiscrete

variable (A : Cover) [TopologicalSpace A.space]

theorem continuous_arrows {Y : Type u} [TopologicalSpace Y] (g : Y → Arrow (Chart A)) :
    Continuous g ↔ Continuous (fun y => (g y).src) ∧ Continuous (fun y => (g y).tgt) ∧
      IsLocallyConstant (fun y => (g y).hom.val) := by
  constructor
  · intro h
    have hc := (coordinates_continuous A).comp h
    exact ⟨hc.fst,hc.snd.fst,(IsLocallyConstant.iff_continuous _).mpr hc.snd.snd⟩
  · rintro ⟨s,t,h⟩
    exact continuous_induced_rng.mpr (s.prodMk (t.prodMk h.continuous))

variable {A} {B : Cover} [TopologicalSpace B.space] (f : Cover.Map A B)

def chartMap : Chart A ⥤ Chart B where
  obj x := ⟨f.map x.val⟩
  map g := ⟨f.hom g.val,(f.equiv g.val _).symm.trans (congrArg f.map g.property)⟩
  map_id _ := Subtype.ext (map_one f.hom)
  map_comp _ _ := Subtype.ext (map_mul f.hom _ _)

variable (hf : Continuous (chartMap f).obj)

def continuousMap : Atlas.Map (atlas A) (atlas B) where
  base := chartMap f
  objects := hf
  arrows := by
    obtain ⟨s,t,c⟩ := (continuous_arrows A id).mp continuous_id
    exact (continuous_arrows B _).mpr ⟨hf.comp s,hf.comp t,c.comp f.hom⟩

theorem label_map {x y : (atlas A).Orb} (p : x ⟶ y) :
    Point.label ((labels B).map ((continuousMap f hf).induced.map p)) =
      f.hom (Point.label ((labels A).map p)) := by
  refine (atlas A).induction
    (fun {_ _} q => Point.label ((labels B).map ((continuousMap f hf).induced.map q)) =
      f.hom (Point.label ((labels A).map q))) ?_ ?_ ?_ p
  · intro x y q
    rw [Atlas.Map.map_segment,label_segment,label_segment,map_one]
  · intro x y g
    rw [Atlas.Map.map_jump,label_jump,label_jump]
    rfl
  · intro x y z p q hp hq
    rw [CategoryTheory.Functor.map_comp,label_comp,label_comp,hp,hq,map_mul]

end Action

end LeanK6.Divisibility.Orbifold
end
