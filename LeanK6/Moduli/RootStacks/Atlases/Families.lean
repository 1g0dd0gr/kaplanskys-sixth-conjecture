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

public import LeanK6.Moduli.RootStacks.Atlases.Derivative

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

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

def matchPoint (x : Room m r) (y : Room n r) (u : Room.From (target F x) y) :
    image F x.base ⟶ y.base :=
  branch F x ≫ Room.decode (target F x) y u

theorem match_derivative (x : Room m r) (y : Room n r) (u : Room.From (target F x) y)
    (v : Directions m r) (w : Directions n r)
    (h : F.direction x.label v = deckDirection hn u.val y.label w) :
    differential F x.base (identify x v) = action (matchPoint F x y u) (identify y w) := by
  have k : rotateBy (target F x) y (Room.decode _ _ u) w = deckDirection hn u.val y.label w := by
    change deckDirection hn (Room.code (target F x) y (Room.decode _ _ u)).val _ _ = _
    rw [Room.code,Equiv.symm_apply_apply]
  rw [differential_lift,h,←k,compatibility,matchPoint,action_comp]

def matchFrame (x : Room m r) (y : Room n r) (e : F.lift x.label = y.label) :
    Room.From (target F x) y := ⟨1,(one_smul _ _).trans e.symm⟩

theorem image_velocity (p : C(ℝ,Room m r)) (q : C(ℝ,Room n r))
    (h : ∀ᶠ t in 𝓝 (0:ℝ), F.lift (p t).label = (q t).label)
    {v : Directions m r} (hp : Line hm (Room.labels p) v) :
    ∃ w : Directions n r, Velocity (Room.bases q) w ∧
      differential F (p 0).base (identify (p 0) v) =
        action (matchPoint F (p 0) (q 0) (matchFrame F _ _ h.self_of_nhds)) w :=
  ⟨_,velocity q (image_line F (p:=Room.labels p) (q:=Room.labels q) h hp),
    match_derivative F _ _ _ _ _ (deck_one hn (q 0).label _).symm⟩

theorem exists_image (p : C(ℝ,Room m r)) (y : Room n r) (e : F.lift (p 0).label = y.label) :
    ∃ q : C(ℝ,Room n r), q 0 = y ∧ ∀ᶠ t in 𝓝 (0:ℝ), F.lift (p t).label = (q t).label := by
  let a : C(ℝ,Labelled n r) := ⟨_,(continuous_lift F).comp (Room.labels p).continuous⟩
  obtain ⟨q,k,t⟩ := Room.local_curve y a e (fun _ => y.iso.scale) continuous_const rfl
  exact ⟨q,k,t.mono fun _ ht => ht.1.symm⟩

theorem image_paths {x z : Room m r} {y w : Room n r}
    (u : Room.From (target F x) y) (v : Room.From (target F z) w)
    (p : point x.base ⟶ point z.base) (q : point y.base ⟶ point w.base)
    (e : u.val * pathEquiv y w q = f (pathEquiv x z p) * v.val) :
    (onCurve F).map p ≫ jump (matchPoint F z w v) =
      jump (matchPoint F x y u) ≫ q := by
  let t := (pathEquiv (target F x) (target F z)).symm (f (pathEquiv x z p))
  have ht : pathEquiv (target F x) (target F z) t = f (pathEquiv x z p) :=
    Equiv.apply_symm_apply _ _
  have l : t ≫ jump (Room.decode (target F z) w v) = jump (Room.decode (target F x) y u) ≫ q := by
    apply (pathEquiv (target F x) w).injective
    rw [path_comp _ (target F z),path_comp _ y,ht,path_jump,path_jump,Room.code,Room.code,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact e.symm
  have h := target_track F x z p t ht
  rw [branch_jump,branch_jump] at h
  rw [matchPoint,matchPoint,jump_comp,jump_comp]
  exact paste h l

theorem image_arc {x z : Room m r} {y w : Room n r} (p : Path x z) (q : Path y w)
    (a : F.lift x.label = y.label) (b : F.lift z.label = w.label) :
    (onCurve F).map (arc p) ≫ jump (matchPoint F z w (matchFrame F z w b)) =
      jump (matchPoint F x y (matchFrame F x y a)) ≫ arc q :=
  image_paths F _ _ _ _ (by rw [path_arc,path_arc,map_one];rfl)

end LeanK6.Divisibility.RootSpace
end

