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

public import LeanK6.Moduli.Stacks.FiniteDescent.Monodromy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}


variable {M N : Cover} {f : Cover.Map N M}

structure Dominates (f : Cover.Map N M) extends Sheets (Point.map f) where
  basic : ∀ x i, Point.finish (meet x i) = x.lift
  lifts : toSheets.Lifts

namespace Dominates

variable (D : Dominates f) {E : LocalSystem (Point M)}
    {b c : E.Z}

theorem value (hb : Probe.Basic E b) {x y : Point M} (p : x ⟶ y) (i j : D.I)
    (u : D.tip x i ⟶ D.tip y j)
    (k : D.meet x i ≫ (Point.map f).map u = p ≫ D.meet y j) :
    b.val _ _ p = E.T (D.meet x i) ((E.pullZ (Point.map f) b).val _ _ u) := by
  have e := congrArg (b.val _ _) k
  rw [b.property,b.property,hb _ (D.basic x i),hb _ (D.basic y j),map_zero,
    add_zero,zero_add] at e
  exact e.symm

include D

theorem injective (hb : Probe.Basic E b) (hc : Probe.Basic E c)
    (eq : E.pullZ (Point.map f) b = E.pullZ (Point.map f) c) : b = c := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
  let i := Classical.arbitrary D.I
  obtain ⟨j,u,k⟩ := D.lifts p i
  rw [D.value hb p i j u k,D.value hc p i j u k,eq]

theorem harmonic (s : Model M) (t : Model N) (hf : t.K.Hol s.K f.map)
    (hb : Probe.Basic E b)
    (k : Probe.HarmonicPeriod t (E.pull (Point.map f)) (E.pullZ (Point.map f) b)) :
    Probe.HarmonicPeriod s E b := by
  let ss := (D.toSheets.semisimple_iff D.lifts connected E).mp k.semisimple
  let c := (Point.canonical theory s).lift E ss (E.classOf b)
  have h : Probe.HarmonicPeriod s E c := Probe.harmonic_lift _ _ _ _
  have a := Point.admissible theory t (t:=s) (f:=f) hf
  have g : E.pullZ (Point.map f) b = E.pullZ (Point.map f) c :=
    (Probe.harmonic_eq _ _ _ k).trans (a.pull E ss (E.classOf b))
  exact (D.injective hb h.basic g).symm ▸ h

end Dominates

def identity (M : Cover) : Cover.Map M M := ⟨MonoidHom.id _,id,fun _ _ => rfl⟩

def dominates_id (M : Cover) : Dominates (identity M) where
  I := Unit
  tip x _ := x
  meet x _ := 𝟙 x
  basic _ _ := one_smul _ _
  lifts := fun {_ _} p _ => ⟨(),p,(Category.id_comp p).trans (Category.comp_id p).symm⟩

theorem hol_id (s : Model M) : s.K.Hol s.K (identity M).map :=
  fun _ => ⟨id,contDiffAt_id,rfl,Eventually.of_forall fun _ => rfl⟩

end LeanK6.Divisibility.FiniteDescent
end

