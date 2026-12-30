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

public import LeanK6.Moduli.RootStacks.Permutations.AlongPath

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Set Topology Orbifold ChartMaps Uniformization
namespace Switch
variable {A D B : Orbifold.Atlas}
variable {F : LocalMap (ChartMaps.product A D) B} {G : LocalMap (ChartMaps.product D A) B}

structure Cross (F : LocalMap (ChartMaps.product A D) B) (G : LocalMap (ChartMaps.product D A) B) where
  app : ∀ {i : A.Obj × D.Obj} {j : D.Obj × A.Obj} {x : A.Obj} {d : D.Obj}
    (h : (x,d) ∈ F.U i) (k : (d,x) ∈ G.U j),
    F.obj i ⟨_,h⟩ ⟶ G.obj j ⟨_,k⟩
  natural : ∀ {i l : A.Obj × D.Obj} {j m : D.Obj × A.Obj}
    {x y : A.Obj} {d e : D.Obj}
    (h : (x,d) ∈ F.U i) (k : (y,e) ∈ F.U l) (r : (d,x) ∈ G.U j) (s : (e,y) ∈ G.U m)
    (a : x ⟶ y) (b : d ⟶ e),
    F.arrow h k (a ×ₘ b) ≫ app k s = app h r ≫ G.arrow r s (b ×ₘ a)
  continuous : ∀ {T : Type} [TopologicalSpace T] {x : T → A.Obj} {d : T → D.Obj},
    Continuous x → Continuous d → ∀ i j (h : ∀ t, (x t,d t) ∈ F.U i) (k : ∀ t, (d t,x t) ∈ G.U j),
    Continuous (fun t => (⟨_,_,app (h t) (k t)⟩ : Orbifold.Arrow B.Obj))

namespace Cross

variable (η : Cross F G)

def left (d : D.Obj) :
    Along F G ((coordinate A D).left d) ((coordinate D A).right d) where
  app {_i _j x} h k := η.app (x:=x) (d:=d) h k
  natural h k r s a := η.natural h k r s a (𝟙 d)
  continuous i j := η.continuous continuous_subtypeVal (continuous_const (y:=d)) i j
    (fun t => t.property.1) (fun t => t.property.2)

def right (x : A.Obj) :
    Along F G ((coordinate A D).right x) ((coordinate D A).left x) where
  app {_i _j d} h k := η.app (x:=x) (d:=d) h k
  natural h k r s b := η.natural h k r s (𝟙 x) b
  continuous i j := η.continuous (continuous_const (y:=x)) continuous_subtypeVal i j
    (fun t => t.property.1) (fun t => t.property.2)

def compare (kA : Normal A) (kD : Normal D) :
    LocalMap.slices kA kD F ⟶ (LocalMap.slices kD kA G).flip := by
  letI := locally kA
  letI := locally kD
  refine { app := fun d => (η.left (D.point d)).induced, naturality := ?_ }
  intro d e p
  apply NatTrans.ext
  funext x
  exact (η.right (A.point x)).induced.naturality p

end Cross
end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
