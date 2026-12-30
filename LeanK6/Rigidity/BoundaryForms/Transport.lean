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

public import LeanK6.Rigidity.BoundaryForms.Product
public import LeanK6.Rigidity.BoundaryForms.Images
public import LeanK6.Moduli.Stacks.GeneralForms.Lemma
public import LeanK6.Moduli.RootStacks.Atlases.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

variable {m n t s a r : ℕ} [NeZero r] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (L : LocalSystem (rootAtlas n r).Orb) (ss : L.Semisimple) (c : L.H)

namespace Gluing

variable {D : Type} [Groupoid.{0} D] {hm hn} {f : Twisted m r →* Twisted n r}
    (U : Gluing D hm hn f) {d d' : D} (γ : d ⟶ d')

theorem period_transport {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    ((rootCanonical hn).lift L ss c).val _ _ (U.total.map (b ×ₘ 𝟙 d')) =
      L.parallel (U.total.map (𝟙 x ×ₘ γ))
        (((rootCanonical hn).lift L ss c).val _ _ (U.total.map (b ×ₘ 𝟙 d))) := by
  let : Fact (2 ≤ m) := ⟨hm⟩
  let : Fact (2 ≤ n) := ⟨hn⟩
  exact RootSpace.period_transport (F := (U.slice d).base) (G := (U.slice d').base)
    ⟨(U.slice d).chart,(U.slice d).hol,GeneralForms.ChartIso.ofEq (U.slice d).square⟩
    ⟨(U.slice d').chart,(U.slice d').hol,GeneralForms.ChartIso.ofEq (U.slice d').square⟩
    (alongPath U.total γ) L ss c b

include ss in
theorem tangent_transport (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hm (L.pull (U.slice d').base) (L.pullH (U.slice d').base c) p v =
      L.parallel (U.total.map (𝟙 (rootPoint p.proj) ×ₘ γ))
        (atLift hm (L.pull (U.slice d).base) (L.pullH (U.slice d).base c) p v) := by
  obtain ⟨η,rfl,hη⟩ := exists_line hm p v
  exact (derivative_pull hm L ss c (U.slice d').admissible hη).unique
    ((derivative_pull hm L ss c (U.slice d).admissible hη).map
      (L.parallel (U.total.map (𝟙 (rootPoint (η 0).proj) ×ₘ γ))).toLinearMap
      (fun s => U.period_transport L ss c γ
        ((rootAtlas m r).segment ⟦Atlas.radial (A:=rootAtlas m r) (project η) s⟧)))

include ss in
theorem direction_transport (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hn L c ((U.slice d').lift p) ((U.slice d').direction p v) =
      L.parallel ((U.slice d').compare p)
        (L.parallel (U.total.map (𝟙 (rootPoint p.proj) ×ₘ γ))
          (L.T ((U.slice d).compare p) (atLift hn L c ((U.slice d).lift p)
            ((U.slice d).direction p v)))) := by
  rw [(U.slice d').derivative_compare L ss c,(U.slice d).derivative_compare L ss c,
    L.T_parallel,U.tangent_transport L ss c γ]

end Gluing

variable (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s)

include ht hs ss hn in
theorem clutch_tangent {y y' : (rootAtlas s r).Orb} (γ : y ⟶ y')
    (p : Labelled t r) (v : (stack r ht).K.E) :
    atLift ht (L.pull ((rootClutch J r).horizontal y'))
      (L.pullH ((rootClutch J r).horizontal y') c) p v =
      L.parallel (((rootClutch J r).vertical (rootPoint p.proj)).map γ)
        (atLift ht (L.pull ((rootClutch J r).horizontal y))
          (L.pullH ((rootClutch J r).horizontal y) c) p v) :=
  GeneralForms.clutch_tangent ht hn L ss c J hs γ p v

variable {F G : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb}
    (hf : (rootCanonical hm).Admissible (rootCanonical hn) F)
    (hg : (rootCanonical hm).Admissible (rootCanonical hn) G)

include hf hg in
theorem equivariant_period (P : (L.pull F).Flat (L.pull G))
    (h : P.pushH (L.pullH F c) = L.pullH G c) {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    ((rootCanonical hn).lift L ss c).val _ _ (G.map b) =
      P.app x (((rootCanonical hn).lift L ss c).val _ _ (F.map b)) :=
  congrArg (fun z => z.val x y b) (Representatives.equivariant hf hg L ss c P h)

include hf hg ss in
theorem equivariant_field (P : (L.pull F).Flat (L.pull G))
    (h : P.pushH (L.pullH F c) = L.pullH G c) (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hm (L.pull G) (L.pullH G c) p v =
      P.app _ (atLift hm (L.pull F) (L.pullH F c) p v) := by
  rw [← h]
  exact atLift_push hm _ (hf.semisimple L ss) (hg.semisimple L ss) _ p v

end LeanK6.Divisibility.RootForms
end
