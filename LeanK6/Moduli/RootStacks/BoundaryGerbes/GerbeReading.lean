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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeBand
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchRead
public import LeanK6.Moduli.RootStacks.Equations.SewRoom
public import LeanK6.Moduli.MarkedSpheres.Gerbe

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

structure Reading (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] where
  point : On m r O
  room : Room m r
  realize : curve (m:=m) (r:=r) point ⟶ room.base

namespace Reading

variable (x y : Reading m r)

def along : (x.point ⟶ y.point) ≃ (x.room.base ⟶ y.room.base) where
  toFun u := inv x.realize ≫ arrowRead (m:=m) (r:=r) _ _ u ≫ y.realize
  invFun v := (arrowRead (m:=m) (r:=r) _ _).symm (x.realize ≫ v ≫ inv y.realize)
  left_inv u := by
    simp only [Category.assoc,IsIso.hom_inv_id,Category.comp_id,IsIso.hom_inv_id_assoc,
      Equiv.symm_apply_apply]
  right_inv v := by
    simp only [Equiv.apply_symm_apply,Category.assoc,IsIso.inv_hom_id,
      Category.comp_id,IsIso.inv_hom_id_assoc]

def encode : (x.point ⟶ y.point) ≃ Room.From x.room y.room :=
  (x.along y).trans (Room.code x.room y.room)

theorem commutes (u : x.point ⟶ y.point) :
    (evaluateCurve m r).map u ≫ y.realize = x.realize ≫ Room.transfer (x.encode y u) := by
  have h : Room.transfer (x.encode y u) = x.along y u :=
    (Room.decode _ _).apply_symm_apply _
  rw [h]
  exact (IsIso.hom_inv_id_assoc _ _).symm

theorem encode_id : (x.encode x (𝟙 _)).val = 1 := by
  change (Room.code x.room x.room
    (inv x.realize ≫ arrowRead (m:=m) (r:=r) _ _ (𝟙 _) ≫ x.realize)).val = 1
  rw [arrowRead_id,Category.id_comp,IsIso.inv_hom_id,Room.code_one]

theorem encode_iff (u : x.point ⟶ y.point) (a : Room.From x.room y.room) :
    x.encode y u = a ↔
      (evaluateCurve m r).map u ≫ y.realize = x.realize ≫ Room.transfer a := by
  rw [commutes,cancel_epi]
  exact (Room.decode _ _).injective.eq_iff.symm

end Reading

def label (p : Labelled m r) : Reading m r where
  point := obj (onto (Room.home p).base).choose
  room := Room.home p
  realize := Classical.choice (onto (Room.home p).base).choose_spec

abbrev moves (p q : Labelled m r) : ((label p).point ⟶ (label q).point) ≃
    {g : Twisted m r // g • q = p} := (label p).encode (label q)

theorem intertwine {A B : Type} [Category A] [Category B]
    (G : A ⥤ B) {x x' y y' : A} {z z' : B} (u : x ⟶ x') (v : z ⟶ z')
    (a : z ⟶ G.obj x) (b : z' ⟶ G.obj x') (c : x ⟶ y) (d : x' ⟶ y')
    (p : y ⟶ y') (q : G.obj y ⟶ G.obj y')
    (e : v ≫ b = a ≫ G.map u) (f : u ≫ d = c ≫ p) (h : G.map p = q) :
    v ≫ b ≫ G.map d = (a ≫ G.map c) ≫ q := by
  rw [← Category.assoc,e,Category.assoc,← CategoryTheory.Functor.map_comp,
    f,CategoryTheory.Functor.map_comp,h,Category.assoc]

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
def sewn (x : Reading t r) (y : Reading s r) : Reading n r where
  point := (project J r O).obj (x.point,y.point)
  room := Sew.room J x.room y.room
  realize := by
    let h : curve (m:=n) (r:=r) ((project J r O).obj (x.point,y.point)) ⟶
        Sew.object J (curve (m:=t) (r:=r) x.point) (curve (m:=s) (r:=r) y.point) :=
      (geometric J r).val.hom.app (x.point,y.point)
    let k := Sew.arrow J x.realize y.realize
    exact h ≫ k

variable {x x' : Reading t r} {y y' : Reading s r}

theorem sewn_commutes (u : x.point ⟶ x'.point) (v : y.point ⟶ y'.point) :
    (sewn J x y).encode (sewn J x' y') ((project J r O).map (u ×ₘ v)) =
      Sew.enter J (x.encode x' u) (y.encode y' v) := by
  apply ((sewn J x y).encode_iff (sewn J x' y') _ _).mpr
  exact intertwine (Sew.functor J r)
    ((evaluateCurve t r).map u ×ₘ (evaluateCurve s r).map v)
    ((evaluateCurve n r).map ((project J r O).map (u ×ₘ v)))
    ((geometric J r).val.hom.app (x.point,y.point)) ((geometric J r).val.hom.app (x'.point,y'.point))
    (x.realize ×ₘ y.realize) (x'.realize ×ₘ y'.realize)
    (Room.transfer (x.encode x' u) ×ₘ Room.transfer (y.encode y' v))
    (Room.transfer (Sew.enter J (x.encode x' u) (y.encode y' v)))
    ((geometric J r).val.hom.naturality (u ×ₘ v))
    (Prod.ext (x.commutes x' u) (y.commutes y' v))
    (Sew.transfer J (x.encode x' u) (y.encode y' v))

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
