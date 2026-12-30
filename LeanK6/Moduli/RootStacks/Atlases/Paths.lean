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

public import LeanK6.Moduli.RootStacks.Atlases.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

variable {x y : Room m r}
local notation "P" => bridge m r
local notation "W" => windows m r

theorem path_jump (x y : Room m r) (g : x.base ⟶ y.base) :
    pathEquiv x y (jump g) = (Room.code x y g).val := by
  change (P).relative x y ((atlas m r).jump g) = (P).tag (x:=x) (y:=y) g
  rw [GroupoidEquivalence.Bridge.relative,(P).label_jump,(P).mark_square,(P).pivot_self]

def arc (p : Path x y) : point x.base ⟶ point y.base :=
  (atlas m r).segment ⟦p.map Room.cont_base⟧

theorem path_arc (p : Path x y) : pathEquiv x y (arc p) = 1 := (P).relative_path p

theorem realize_jump {p q : Labelled m r} (t : Twisted m r) (e : t • q = p) :
    (realize m r).map (modelEdge p q t) =
      jump (Room.exchange (x:=Room.home p) (y:=Room.home q) ⟨t,e⟩) := by
  let a : Room.From (Room.home p) (Room.home q) := ⟨t,e⟩
  apply (pathEquiv (Room.home p) (Room.home q)).injective
  have h : Room.transfer a = Room.exchange a := by
    change Groupoid.inv (𝟙 _) ≫ Room.exchange a ≫ 𝟙 _ = _
    simp
  change _ = pathEquiv (Room.home p) (Room.home q) (jump (Room.exchange a))
  rw [path_realize,← h,path_jump]
  exact (congrArg Subtype.val ((Room.decode _ _).symm_apply_apply a)).symm

theorem realize_lift {p q : Labelled m r} (t : Twisted m r) (e : t • q = p) :
    (realize m r).map (modelEdge p q t) =
      jump (lift Fact.out (around p.proj) (around q.proj) (turns m r t)
        ((rotate_turns t q).trans (congrArg Bundle.TotalSpace.proj e))) :=
  realize_jump t e

theorem realize_inertia (p : Labelled m r) (t : MulAction.stabilizer (Twisted m r) p) :
    loopEquiv (Room.home p) (jump (lift Fact.out (around p.proj) (around p.proj)
      (turns m r t.val) ((rotate_turns t.val p).trans
        (congrArg Bundle.TotalSpace.proj (MulAction.mem_stabilizer_iff.mp t.property))))) = t.val := by
  erw [← realize_lift t.val (MulAction.mem_stabilizer_iff.mp t.property)]
  exact path_realize p p t.val

def shift (x : Room m r) : point (fromStable x.label.proj) ⟶ point x.base :=
  (W).shift (origin m r) Room.home x

theorem shift_jump (x : Room m r) :
    ∃ g : fromStable x.label.proj ⟶ x.base, shift x = jump g := by
  refine ⟨(P).change (x:=Room.home x.label) (y:=x) (one_smul (Twisted m r) x.label),?_⟩
  exact (W).shift_eq (origin m r) Room.home (fun _ => rfl) x

theorem continuous_path (p : Path x y) :
    (realize m r).map (modelEdge x.label y.label 1) ≫ shift y = shift x ≫ arc p :=
  (W).read_arc (origin m r) Room.home p

theorem all_paths (x y : Room m r) (p : point x.base ⟶ point y.base) :
    (realize m r).map (modelEdge x.label y.label (pathEquiv x y p)) ≫ shift y = shift x ≫ p :=
  (W).read_path (origin m r) Room.home p

theorem finish_jump {p q : Point (labelled m r)} (t : p ⟶ q)
    (f : (atlas m r).point ((realize m r).obj p) ⟶ (atlas m r).point ((realize m r).obj q))
    (h : (realize m r).map t = (atlas m r).jump f) : Point.finish t = p.lift := by
  let x := Room.home (r:=r) (m:=m) p.lift
  let y := Room.home (r:=r) (m:=m) q.lift
  have e : (t : Twisted m r) = (Room.code x y f).val := by
    refine (path_realize p.lift q.lift t).symm.trans ?_
    exact (congrArg (pathEquiv x y) h).trans (path_jump x y f)
  exact (congrArg (fun g : Twisted m r => g • y.label) e).trans (Room.code x y f).property

theorem reached (b : (atlas m r).Orb) :
    ∃ p : Point (labelled m r), Nonempty ((atlas m r).point ((realize m r).obj p) ⟶
      (atlas m r).point b) := by
  obtain ⟨x,h⟩ := (P).fixed ((atlas m r).point b)
  obtain ⟨a,_⟩ := shift_jump (show Room m r from x)
  exact ⟨modelPoint (Room.label x),⟨a ≫ eqToHom h⟩⟩

end LeanK6.Divisibility.RootSpace
end

