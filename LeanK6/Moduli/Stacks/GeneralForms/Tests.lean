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

public import LeanK6.Moduli.Stacks.GeneralForms.DirectionalValues
public import LeanK6.Moduli.Stacks.GeneralForms.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]

structure Test (A : Type) [Groupoid.{0} A] where
  model : Cover
  metric : Model model
  map : Point model ⥤ A

namespace Test

variable (P : Test A) (Q : Test B) (E : LocalSystem A) (b : E.Z)

abbrev Harmonic := Probe.HarmonicPeriod P.metric (E.pull P.map) (E.pullZ P.map b)

variable (L : LocalSystem B) (c : L.Z)

structure Lift (F : A ⥤ B) where
  map : Cover.Map P.model Q.model
  hol : P.metric.K.Hol Q.metric.K map.map
  square : Point.map map ⋙ Q.map = P.map ⋙ F

theorem lift_harmonic {F : A ⥤ B} (φ : P.Lift Q F) (h : Q.Harmonic L c) :
    P.Harmonic (L.pull F) (L.pullZ F c) := by
  change Probe.HarmonicPeriod P.metric (L.pull (P.map ⋙ F)) (L.pullZ (P.map ⋙ F) c)
  rw [← φ.square]
  exact Probe.harmonic_pull P.metric _ _ h φ.map φ.hol

theorem class_unique (h : P.Harmonic E b) {E' : LocalSystem A} (b' : E'.Z)
    (h' : P.Harmonic E' b') (T : E.Flat E') (eq : T.pushH (E.classOf b) = E'.classOf b')
    {x y : Point P.model} (q : x ⟶ y) :
    b'.val _ _ (P.map.map q) = T.app (P.map.obj x) (b.val _ _ (P.map.map q)) := by
  let t : (E.pull P.map).Flat (E'.pull P.map) :=
    ⟨fun z => T.app (P.map.obj z),fun p u => T.natural (P.map.map p) u⟩
  have eq' : t.pushH ((E.pull P.map).classOf (E.pullZ P.map b)) =
      (E'.pull P.map).classOf (E'.pullZ P.map b') := congrArg (E'.pullH P.map) eq
  have k := (Point.canonical theory P.metric).natural t h.semisimple h'.semisimple
    ((E.pull P.map).classOf (E.pullZ P.map b))
  rw [eq',← Probe.harmonic_eq _ _ _ h,← Probe.harmonic_eq _ _ _ h'] at k
  exact congrArg (fun z => z.val x y q) k

theorem transport {F G : A ⥤ B} (α : F ⟶ G)
    (hf : P.Harmonic (L.pull F) (L.pullZ F c)) (hg : P.Harmonic (L.pull G) (L.pullZ G c))
    {x y : Point P.model} (q : x ⟶ y) :
    c.val _ _ (G.map (P.map.map q)) =
      L.parallel (α.app (P.map.obj x)) (c.val _ _ (F.map (P.map.map q))) :=
  P.class_unique _ _ hf _ hg (L.forward α) (L.prism_class α (L.classOf c)) q

theorem canonical {r : Representatives A}
    (h : (Point.canonical theory P.metric).Admissible r P.map) (ss : E.Semisimple) (c : E.H) :
    P.Harmonic E (r.lift E ss c) := by
  unfold Harmonic
  rw [← h.pull E ss c]
  exact Probe.harmonic_lift _ _ _ _

end Test

variable {X : Orbifold.Atlas} {I : Type*} (P : I → Test X.Orb)

inductive Generated : ∀ {x y : X.Orb}, (x ⟶ y) → Prop
  | image (i : I) {x y : Point (P i).model} (g : x ⟶ y) : Generated ((P i).map.map g)
  | jump {x y : X.Obj} (g : x ⟶ y) : Generated (X.jump g)
  | comp {x y z : X.Orb} {u : x ⟶ y} {v : y ⟶ z} :
      Generated u → Generated v → Generated (u ≫ v)

def Spans : Prop := ∀ ⦃x y : X.Orb⦄ (p : x ⟶ y), Generated P p

theorem spans_of_full (i : I) [(P i).map.Full] (onto : Function.Surjective (P i).map.obj) :
    Spans P := by
  intro x y p
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  obtain ⟨q,rfl⟩ := (P i).map.map_surjective p
  exact Generated.image i q

variable (cover : Spans P)

include cover in
theorem test_equivariance {E L : LocalSystem X.Orb} (b : E.Z) (c : L.Z)
    (nb : Normalized E b) (nc : Normalized L c)
    (hb : ∀ i, (P i).Harmonic E b) (hc : ∀ i, (P i).Harmonic L c)
    (T : E.Flat L) (eq : T.pushH (E.classOf b) = L.classOf c) :
    c = T.pushZ b := by
  apply Subtype.ext
  funext x y q
  change c.val x y q = T.app x (b.val x y q)
  induction cover q with
  | image i p => exact (P i).class_unique E b (hb i) c (hc i) T eq p
  | jump g => rw [nb,nc,map_zero]
  | comp hu hv i j =>
    rw [b.property,c.property,map_add,T.natural,i,j]

include cover in
theorem test_homotopy {F G : X.Orb ⥤ B} (α : F ⟶ G) (E : LocalSystem B) (b : E.Z)
    (nf : Normalized (E.pull F) (E.pullZ F b)) (ng : Normalized (E.pull G) (E.pullZ G b))
    (hf : ∀ i, (P i).Harmonic (E.pull F) (E.pullZ F b))
    (hg : ∀ i, (P i).Harmonic (E.pull G) (E.pullZ G b)) :
    E.pullZ G b = (E.forward α).pushZ (E.pullZ F b) :=
  test_equivariance P cover _ _ nf ng hf hg _ (E.prism_class α (E.classOf b))


end LeanK6.Divisibility.GeneralForms
end
