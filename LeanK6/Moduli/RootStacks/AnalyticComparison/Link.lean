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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Span

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

namespace Span
variable (P : Span A B)

structure Link (F : Family A Y) (G : Family B Y) where
  obj : ∀ t, P.Match (F.obj t) (G.obj t)
  chart : ∀ i t, P.Match (F.chart i t).base (G.chart i t).base
  cont : ∀ i, Near (fun t => (chart i t).point) i
  square : ∀ i t, (chart i t).map (obj t) (F.chart i t).arrow = (G.chart i t).arrow

theorem Match.view {a b : A.Obj} {c d : B.Obj} {u : Frame a} {v : Frame b}
    {w : Frame c} {z : Frame d} (r : P.Match a c) (s : P.Match b d)
    (l : P.Match u.base w.base) (k : P.Match v.base z.base)
    (hl : l.map r u.arrow = w.arrow) (hk : k.map s v.arrow = z.arrow) (p : a ⟶ b) :
    l.map k (u.view v p) = w.view z (r.map s p) := by
  unfold Frame.view
  rw [Match.map_comp _ r,Match.map_comp _ s,Match.map_inv,hl,hk]

namespace Link
variable {P} {F F' F'' : Family A Y} {G G' G'' : Family B Y}
    (L : P.Link F G) (K : P.Link F' G') (M : P.Link F'' G'')

def symm : P.symm.Link G F where
  obj t := (L.obj t).symm
  chart i t := (L.chart i t).symm
  cont i := L.cont i
  square i t := by rw [← L.square,Match.map_symm]

variable [Regular A] [Regular B]

def map (p : F ⟶ F') : G ⟶ G' where
  app t := (L.obj t).map (K.obj t) (p.app t)
  cont t := by
    have h := (Match.near (L.chart t) (K.chart t) _ (L.cont t) (K.cont t)).mp (p.cont t)
    exact h.congr (Filter.Eventually.of_forall (fun z => congrArg pack
      (Match.view P (L.obj z) (K.obj z) (L.chart t z) (K.chart t z)
        (L.square t z) (K.square t z) (p.app z))))

@[simp] theorem map_id : L.map L (𝟙 F) = 𝟙 G :=
  Family.Hom.ext fun t => Match.map_id (L.obj t)

theorem map_comp (p : F ⟶ F') (q : F' ⟶ F'') :
    L.map M (p ≫ q) = L.map K p ≫ K.map M q :=
  Family.Hom.ext fun t => Match.map_comp _ (K.obj t) _ _ _

def homEquiv : (F ⟶ F') ≃ (G ⟶ G') where
  toFun := L.map K
  invFun := L.symm.map K.symm
  left_inv p := Family.Hom.ext (fun t => Match.map_symm (L.obj t) (K.obj t) (p.app t))
  right_inv p := Family.Hom.ext (fun t => Match.map_symm (L.obj t).symm (K.obj t).symm (p.app t))

end Link

structure Lift (F : Family A Y) where
  obj : Y → B.Obj
  base : Y → Y → B.Obj
  value : ∀ t, P.Match (F.obj t) (obj t)
  localValue : ∀ i t, P.Match (F.chart i t).base (base i t)
  cont : ∀ i, Near (fun t => (localValue i t).point) i

namespace Lift
variable {P} {F : Family A Y} (L : P.Lift F)

def chart (i t : Y) : Frame (L.obj t) :=
  ⟨L.base i t,(L.localValue i t).map (L.value t) (F.chart i t).arrow⟩

def family : Family B Y where
  obj := L.obj
  chart := L.chart
  coherent i := by
    filter_upwards [F.coherent i,(L.cont i).eventually] with j h g
    have a := (Match.near (L.localValue i) (L.localValue j) _ g (L.cont j)).mp h
    refine a.congr (Filter.Eventually.of_forall (fun t => congrArg pack ?_))
    have e := Match.view P (u:=F.chart i t) (v:=F.chart j t) (w:=L.chart i t) (z:=L.chart j t)
      (L.value t) (L.value t) (L.localValue i t) (L.localValue j t) rfl rfl (𝟙 _)
    rw [Match.map_id] at e
    exact e

def link : P.Link F L.family where
  obj := L.value
  chart := L.localValue
  cont := L.cont
  square _ _ := rfl

end Lift

end Span

end LeanK6.Divisibility.RootComparison
end
