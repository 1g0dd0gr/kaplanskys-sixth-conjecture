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

public import LeanK6.Rigidity.CutMonodromy.CutComplement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
variable {n : ℕ}

def partition (A : LabeledCut n) : Finset (Finset (Fin n)) := {A.side,A.sideᶜ}

theorem alternatives {A B : LabeledCut n} (same : A.partition = B.partition) :
    A.side = B.side ∨ A.side = B.sideᶜ := by
  have m : A.side ∈ B.partition := same ▸ Finset.mem_insert_self _ _
  simpa only [partition,Finset.mem_insert,Finset.mem_singleton] using m

theorem compose (a b : Disk n) (u : Motion n) :
    conjMotion (a*b) u = conjMotion a (conjMotion b u) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change a*b*u.1.val*(a*b)⁻¹ = a*(b*u.1.val*b⁻¹)*a⁻¹
    group
  · funext i
    change u.2 ((positions n (a*b)).symm i) = u.2 ((positions n b).symm ((positions n a).symm i))
    rw [map_mul]
    rfl

variable {α : Type*} (p : List α)

theorem track (g : colored p) : ((deck p).track (startPoint p.length) (braid p g)).val =
    positions p.length g.val := by
  obtain ⟨γ,hγ⟩ := PathClasses.onto ((artin p).symm g)
  let t := (Geo.action (young p.get)).endpoint (Geo.origin p.length) γ
  obtain ⟨b,hb⟩ := (Geo.action (young p.get)).ends_endpoint (Geo.origin p.length) γ
  have eq : closeBare p t b = γ := Path.ext (funext hb)
  have read : artin p (PathClasses.loop γ) = g := by
    rw [hγ,MulEquiv.apply_symm_apply]
  have tr := braid_track_path p t b
  rw [eq,read] at tr
  rw [tr,← read,artin_track]
  rfl

theorem change_labels (g : colored p) (u : Motion p.length) :
    motionLift p (conjMotion g.val u) = braid p g * motionLift p u * (braid p g)⁻¹ := by
  have b : orderedIn p (conjMotion g.val u).1 = g * orderedIn p u.1 * g⁻¹ := Subtype.ext rfl
  have w := braid_wind_move p g u.2
  dsimp only at w
  rw [track] at w
  change braid p g * wind p u.2 = wind p (conjMotion g.val u).2 * braid p g at w
  have v : wind p (conjMotion g.val u).2 = braid p g * wind p u.2 * (braid p g)⁻¹ := by
    rw [w,mul_inv_cancel_right]
  change braid p (orderedIn p (conjMotion g.val u).1) * wind p (conjMotion g.val u).2 =
    braid p g * (braid p (orderedIn p u.1) * wind p u.2) * (braid p g)⁻¹
  rw [b,v,map_mul,map_mul,map_inv]
  group

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

def turn (A : LabeledCut p.length) := push p h y A.motion

theorem opposite (A : LabeledCut p.length) :
    ∃ B : LabeledCut p.length, B.side = A.sideᶜ ∧ turn p h y B = turn p h y A := by
  obtain ⟨c,e⟩ := A.straighten
  let B := mk c A.t (p.length - A.t) (show A.t + (p.length - A.t) ≤ p.length by
    rw [Nat.add_sub_of_le A.width_le])
  refine ⟨B,?_,?_⟩
  · rw [A.side_eq_of_motion e]
    ext i
    simp only [B,mem,Finset.mem_compl,not_and,Nat.add_sub_of_le A.width_le,first,
      Nat.zero_add,Nat.zero_le,true_implies,not_lt]
    have := ((positions p.length c).symm i).isLt
    omega
  · change push p h y (conjMotion c (geoMotion p.length A.t (A.t + (p.length-A.t)))) =
      push p h y A.motion
    rw [e,first_motion,Nat.add_sub_of_le A.width_le,complementary p h y c A.t A.width_le]

theorem classify (A B : LabeledCut p.length) (same : A.partition = B.partition) :
    ∃ g : colored p, positions p.length g.val = 1 ∧
      turn p h y A = framedSpherePush p h y (braid p g) * turn p h y B *
        (framedSpherePush p h y (braid p g))⁻¹ := by
  have e : ∃ C : LabeledCut p.length, A.side = C.side ∧ turn p h y C = turn p h y B := by
    rcases alternatives same with s|s
    · exact ⟨B,s,rfl⟩
    obtain ⟨C,sc,t⟩ := opposite p h y B
    exact ⟨C,s.trans sc.symm,t⟩
  obtain ⟨C,sc,t⟩ := e
  obtain ⟨g,pg,m⟩ := same_side A C sc
  have cg : g ∈ colored p := by
    rw [colors,Subgroup.mem_comap,pg]
    exact Subgroup.one_mem _
  let d : colored p := ⟨g,cg⟩
  refine ⟨d,pg,?_⟩
  rw [← t,turn,turn,push,MonoidHom.comp_apply,MonoidHom.comp_apply,m,change_labels p d,
    map_mul,map_mul,map_inv]

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
