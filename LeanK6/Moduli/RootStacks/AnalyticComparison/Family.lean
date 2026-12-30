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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Neighborhood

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

structure Frame {X : Type} [Groupoid.{0} X] (x : X) where
  base : X
  arrow : base ⟶ x

namespace Frame
variable {X : Type} [Groupoid.{0} X] {x y z : X}

def self (x : X) : Frame x := ⟨x,𝟙 x⟩

def view (u : Frame x) (v : Frame y) (p : x ⟶ y) : u.base ⟶ v.base :=
  u.arrow ≫ p ≫ inv v.arrow

def push (u : Frame x) (p : x ⟶ y) : Frame y := ⟨u.base,u.arrow ≫ p⟩

@[simp] theorem view_self (x y : X) (p : x ⟶ y) : (self x).view (self y) p = p := by
  simp [self,view]

@[simp] theorem view_id (u : Frame x) : u.view u (𝟙 x) = 𝟙 u.base := by
  simp [view]

@[simp] theorem view_comp (u : Frame x) (v : Frame y) (w : Frame z) (p : x ⟶ y) (q : y ⟶ z) :
    u.view v p ≫ v.view w q = u.view w (p ≫ q) := by
  simp [view]

@[simp] theorem view_inv (u : Frame x) (v : Frame y) (p : x ⟶ y) :
    inv (u.view v p) = v.view u (inv p) := by
  simp [view]

theorem view_push (u : Frame x) (v : Frame y) (p : x ⟶ z) (q : y ⟶ z) :
    (u.push p).view (v.push q) (𝟙 z) = u.view v (p ≫ inv q) := by
  simp [view,push]

end Frame

structure Family (A : Orbifold.Atlas) (Y : Type) [TopologicalSpace Y] where
  obj : Y → A.Obj
  chart : Y → ∀ y, Frame (obj y)
  coherent : ∀ i, ∀ᶠ j in 𝓝 i,
    ArrowNear A (fun t => (chart i t).view (chart j t) (𝟙 _)) j

namespace Family

variable (F G H : Family A Y)

def trivial (A : Orbifold.Atlas) (p : C(Y,A.Obj)) : Family A Y where
  obj := p
  chart _ t := Frame.self (p t)
  coherent i := Filter.Eventually.of_forall fun j => by
    simpa only [Frame.view_self] using
      (ArrowNear.unit (A:=A) (Near.of_continuous (y:=j) p.continuous))

theorem near_chart (i : Y) : Near (fun y => (F.chart i y).base) i :=
  (F.coherent i).self_of_nhds.src

def restrict (q : C(Z,Y)) : Family A Z where
  obj z := F.obj (q z)
  chart i z := F.chart (q i) (q z)
  coherent i := ((q.continuous.continuousAt.eventually (F.coherent (q i)))).mono
    fun _ h => h.comp (Near.of_continuous q.continuous)

structure Hom where
  app : ∀ t, F.obj t ⟶ G.obj t
  cont : ∀ t, ArrowNear A (fun s => (F.chart t s).view (G.chart t s) (app s)) t

namespace Hom
variable {F G H}

@[ext] theorem ext {p q : Hom F G} (h : ∀ t, p.app t = q.app t) : p = q := by
  cases p
  cases q
  congr
  exact funext h

def id (F : Family A Y) : Hom F F where
  app _ := 𝟙 _
  cont t := (F.coherent t).self_of_nhds

def comp [Regular A] (p : Hom F G) (q : Hom G H) : Hom F H where
  app t := p.app t ≫ q.app t
  cont t := by simpa only [Frame.view_comp] using (p.cont t).mul (q.cont t)

def inverse [Regular A] (p : Hom F G) : Hom G F where
  app t := inv (p.app t)
  cont t := by simpa only [Frame.view_inv] using (p.cont t).inverse

def restrict (p : Hom F G) (q : C(Z,Y)) : Hom (F.restrict q) (G.restrict q) where
  app t := p.app (q t)
  cont t := (p.cont (q t)).comp (Near.of_continuous q.continuous)

end Hom

instance groupoid [Regular A] : Groupoid.{0} (Family A Y) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inverse
  id_comp p := Hom.ext (fun t => Category.id_comp (p.app t))
  comp_id p := Hom.ext (fun t => Category.comp_id (p.app t))
  assoc p q r := Hom.ext (fun t => Category.assoc (p.app t) (q.app t) (r.app t))
  inv_comp p := Hom.ext (fun t => IsIso.inv_hom_id (p.app t))
  comp_inv p := Hom.ext (fun t => IsIso.hom_inv_id (p.app t))

variable [Regular A]

def pull (A : Orbifold.Atlas) [Regular A] (q : C(Z,Y)) : Family A Y ⥤ Family A Z where
  obj F := F.restrict q
  map p := Hom.restrict p q

theorem pull_id : pull A (ContinuousMap.id Y) = 𝟭 _ := rfl

theorem pull_comp (q : C(Z,Y)) (g : C(W,Z)) :
    pull A (q.comp g) = pull A q ⋙ pull A g := rfl

variable {F G H}

theorem on_overlap (p : F ⟶ G) (i j t : Y)
    (hi : ArrowNear A (fun s => (F.chart i s).view (F.chart t s) (𝟙 _)) t)
    (hj : ArrowNear A (fun s => (G.chart j s).view (G.chart t s) (𝟙 _)) t) :
    ArrowNear A (fun s => (F.chart i s).view (G.chart j s) (p.app s)) t := by
  simpa only [Frame.view_inv,Frame.view_comp,IsIso.inv_id,Category.id_comp,Category.comp_id]
    using (hi.mul (p.cont t)).mul hj.inverse

@[simp] theorem app_id (t : Y) : (𝟙 F : F ⟶ F).app t = 𝟙 (F.obj t) := rfl
@[simp] theorem app_comp (p : F ⟶ G) (q : G ⟶ H) (t : Y) :
    (p ≫ q).app t = p.app t ≫ q.app t := rfl
@[simp] theorem app_inv (p : F ⟶ G) (t : Y) : (inv p).app t = inv (p.app t) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

def framings (x y : C(Y,A.Obj)) :
    (trivial A x ⟶ trivial A y) ≃ {a : ∀ t, x t ⟶ y t // Continuous (fun t => pack (a t))} where
  toFun p := ⟨p.app,Near.continuous_iff.mpr fun t => by
    simpa only [trivial,Frame.view_self] using p.cont t⟩
  invFun a := ⟨a.val,fun t => by
    simpa only [trivial,Frame.view_self] using Near.of_continuous (y:=t) a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Family

end LeanK6.Divisibility.RootComparison
end
