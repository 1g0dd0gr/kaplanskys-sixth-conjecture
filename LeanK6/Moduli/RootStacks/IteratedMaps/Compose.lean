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

public import LeanK6.Moduli.RootStacks.IteratedMaps.Axis
public import LeanK6.Rigidity.BoundaryForms.AtlasModel
public import LeanK6.Moduli.Stacks.LocalCharts.Intervals

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600


open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootTransfer
open Cochain Moduli RootForms
open scoped RealInnerProductSpace CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal

variable {D : Type} [Groupoid.{0} D] {m n t s a r : ℕ} [NeZero r]
  {hm : 2 ≤ m} {hn : 2 ≤ n}

open Presentations

def Carries (hm : 2 ≤ m) {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb}
    (α : F ⟶ G) : Prop :=
  ∀ (E : LocalSystem (rootAtlas n r).Orb) (_ : E.Semisimple) (b : E.H)
    (p : Labelled m r) (v : (stack r hm).K.E),
    atLift hm (E.pull G) (E.pullH G b) p v =
      E.parallel (α.app (rootPoint p.proj))
        (atLift hm (E.pull F) (E.pullH F b) p v)

namespace Carries

variable {F G H : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb} {α : F ⟶ G}

theorem trans {β : G ⟶ H} (h : Carries hm α) (k : Carries hm β) :
    Carries hm (α ≫ β) := by
  intro E ss b p v
  rw [NatTrans.comp_app,E.parallel_comp,k E ss b p v,h E ss b p v]

theorem replace {F' G' : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb} {β : F' ⟶ G'}
    (h : Carries hm β) (u : F = F') (w : G = G')
    (e : ∀ x, HEq (α.app x) (β.app x)) : Carries hm α := by
  subst F' G'
  have : α = β := NatTrans.ext (funext fun x => eq_of_heq (e x))
  rwa [this]

theorem post (h : Carries hm α) (T : (rootAtlas n r).Orb ⥤ (rootAtlas t r).Orb)
    (sem : ∀ E : LocalSystem (rootAtlas t r).Orb, E.Semisimple → (E.pull T).Semisimple) :
    Carries hm (CategoryTheory.Functor.whiskerRight α T) := by
  intro E ss b p v
  have e := h (E.pull T) (sem E ss) (E.pullH T b) p v
  rw [Chart.compose_pull,Chart.compose_pull,pull_parallel] at e
  exact e

theorem pre {ht : 2 ≤ t} {f : Twisted t r →* Twisted m r}
    (h : Carries hm α) (L : Slice ht hm f)
    (semF : ∀ E : LocalSystem (rootAtlas n r).Orb, E.Semisimple → (E.pull F).Semisimple)
    (semG : ∀ E : LocalSystem (rootAtlas n r).Orb, E.Semisimple → (E.pull G).Semisimple) :
    Carries ht (CategoryTheory.Functor.whiskerLeft L.base α) := by
  intro E ss b p v
  erw [← Chart.compose_pull L.base F,← Chart.compose_pull L.base G,
    ← L.pull_source _ (semG E ss) (E.pullH G b) p v,L.pull_target,
    ← L.pull_source _ (semF E ss) (E.pullH F b) p v,L.pull_target,
    pull_parallel,pull_parallel,h E ss b (L.lift p) (L.direction p v),
    ← E.parallel_comp,← E.parallel_comp]
  rw [← α.naturality (inv (L.compare p))]
  rfl

theorem at_slice {ht : 2 ≤ t} {f : Twisted t r →* Twisted m r}
    (h : Carries hm α) {T : (rootAtlas t r).Orb ⥤ (rootAtlas m r).Orb}
    (realizes : ∃ L : Slice ht hm f, L.base = T)
    (semF : ∀ E : LocalSystem (rootAtlas n r).Orb, E.Semisimple → (E.pull F).Semisimple)
    (semG : ∀ E : LocalSystem (rootAtlas n r).Orb, E.Semisimple → (E.pull G).Semisimple) :
    Carries ht (CategoryTheory.Functor.whiskerLeft T α) := by
  obtain ⟨L,rfl⟩ := realizes
  exact h.pre L semF semG

end Carries

end LeanK6.Divisibility.RootTransfer
end
