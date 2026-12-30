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

public import LeanK6.Moduli.RootStacks.IteratedMaps.Extension
public import LeanK6.Rigidity.BoundaryForms.Gluing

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

open LeanK6.PeriodMaps.Sphere.Geo.Latitude

section

variable (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (E : LocalSystem (rootAtlas n r).Orb) (ss : E.Semisimple)

include ht hs hn ss

theorem clutch_semisimple (d : (rootAtlas s r).Orb) :
    (E.pull (atPoint (rootClutch J r).induced d)).Semisimple := by
  obtain ⟨q,hq⟩ := labelled_surj (rootValue d)
  have e : rootPoint q.proj = d := congrArg rootPoint hq
  subst d
  have f : atPoint (rootClutch J r).induced (rootPoint q.proj) =
      (Slice.outside J ht hs hn q).base :=
    CategoryTheory.Functor.hext (fun _ => rfl)
      (fun _ _ p => heq_of_eq ((rootClutch J r).map_horizontal p _))
  rw [f]
  exact (Slice.outside J ht hs hn q).geometric.semisimple E ss

theorem reverse_semisimple (d : (rootAtlas t r).Orb) :
    (E.pull (atPoint (reverse J r) d)).Semisimple := by
  obtain ⟨p,hp⟩ := labelled_surj (rootValue d)
  have e : rootPoint p.proj = d := congrArg rootPoint hp
  subst d
  have f : atPoint (reverse J r) (rootPoint p.proj) =
      (Slice.inside J ht hs hn p).base :=
    CategoryTheory.Functor.hext (fun _ => rfl)
      (fun _ _ q => heq_of_eq ((rootClutch J r).map_vertical _ q))
  rw [f]
  exact (Slice.inside J ht hs hn p).geometric.semisimple E ss

end

variable (left : ∀ {t s n a : ℕ} (J : Join t s n a) (ht : 2 ≤ t) (_ : 2 ≤ s) (_ : 2 ≤ n),
    Axis ht (rootClutch J r).induced)
  (right : ∀ {t s n a : ℕ} (J : Join t s n a) (_ : 2 ≤ t) (hs : 2 ≤ s) (_ : 2 ≤ n),
    Axis hs (reverse J r))

include left right

theorem built_axis {U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb}
    (h : Built r hm U) : Axis hm U := by
  induction h with
  | identity h => exact Axis.first _ r h
  | clutch J ht hs hn => exact left J ht hs hn
  | reverse J ht hs hn => exact right J ht hs hn
  | mark _ hn c ih =>
    exact ih.post _ ((Slice.marking r hn c).geometric.semisimple)
  | @outer m n s t a D _ hm hn f U _ lifts J hs ht P ih =>
    exact Axis.extend P (rootClutch J r).induced ih lifts (left J hn hs ht)
      (fun d E ss => clutch_semisimple (hn:=ht) J hn hs E ss d)
  | @inner m n s t a D _ hm hn f U _ lifts J hs ht P ih =>
    exact Axis.extend P (RootTransfer.reverse J r) ih lifts (right J hs hn ht)
      (fun d E ss => reverse_semisimple (hn:=ht) J hs hn E ss d)

theorem iterate {f : Twisted m r →* Twisted n r} (U : Gluing D hm hn f) : Axis hm U.total :=
  built_axis left right U.built

end LeanK6.Divisibility.RootTransfer
end
