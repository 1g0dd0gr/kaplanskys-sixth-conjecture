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

public import LeanK6.Moduli.MarkedSpheres.Equivariant
public import LeanK6.Moduli.Stacks.Orbifolds.RootedComposition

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

namespace Chart
variable [NeZero r] {x : Stable m r} {C : Tree m}
variable (c : Chart C x) (hm : 2 ≤ m)

theorem enter_open : IsOpenEmbedding (c.enter hm) :=
  c.open_U.isOpenEmbedding_subtypeVal.comp (c.homeomorph hm).symm.isOpenEmbedding

def functor : Action.Chart c.model ⥤ Action.Chart (rooted m r) :=
  Action.chartMap (c.inclusion hm)

theorem object_open : IsOpenEmbedding (c.functor hm).obj :=
  (Action.chartHomeo (rooted m r)).symm.isOpenEmbedding.comp
    ((c.enter_open hm).comp (Action.chartHomeo c.model).isOpenEmbedding)

def atlasMap : Orbifold.Atlas.Map (Action.atlas c.model) (rootAtlas m r) :=
  Action.continuousMap (c.inclusion hm) (c.object_open hm).continuous

theorem arrow {p q : c.space} (g : Gauge m r)
    (e : rotate g (c.enter hm q) = c.enter hm p) :
    ∃! a : C.Flags r, C.includeFlags r hm a = g ∧ c.act a q = p := by
  have h : rotate g (c.enter hm q) ∈ c.K := e.symm ▸ c.sub (c.enter_mem hm p)
  have fix := c.separate g _ (c.sub (c.enter_mem hm q)) h
  obtain ⟨a,ha⟩ := c.include_onto hm g fix
  refine ⟨a,⟨ha,c.enter_injective hm ?_⟩,fun _ b => Tree.include_injective hm (b.1.trans ha.symm)⟩
  rw [c.enter_act,ha,e]

instance faithful : (c.functor hm).Faithful where
  map_injective h := Subtype.ext (Tree.include_injective hm (congrArg Subtype.val h))

instance full : (c.functor hm).Full where
  map_surjective := by
    intro p q g
    obtain ⟨a,ha,_⟩ := c.arrow hm (p:=p.val) (q:=q.val) g.val g.property
    exact ⟨⟨a,ha.2⟩,Subtype.ext ha.1⟩

theorem essential_image (y : Stable m r) :
    forget y ∈ c.base ↔ ∃ (p : c.space) (g : Gauge m r), rotate g (c.enter hm p) = y := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨g,hg⟩ := orbit_iff.mpr e
    exact ⟨c.read ⟨z,hz⟩,g,by rw [c.entered]; exact hg⟩
  rintro ⟨p,g,rfl⟩
  exact ⟨_,c.enter_mem hm p,orbit_iff.mp ⟨g,rfl⟩⟩

end Chart

end LeanK6.Divisibility.Moduli
end
