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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchPaired
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchOne

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Orbifold ChartMaps
open scoped CategoryTheory.Prod
namespace Composite

variable {A B C D E Z : Orbifold.Atlas}

def separate (L : Orbifold.Atlas.Family A B D) (H : D.Orb ⥤ C.Orb) :
    CategoryTheory.Functor.uncurry.obj (Uniformization.Normal.Slices.family L H).flip ≅
      L.induced ⋙ H :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact (H.map_comp ((L.horizontal x.2).map f.1) ((L.vertical y.1).map f.2)).symm)

variable (P : Orbifold.Atlas.Map A C) (Q : Orbifold.Atlas.Map B D)
    (R : Orbifold.Atlas.Map Z E) (F : Orbifold.Atlas.Family C D E)
    (L : LocalMap (product A B) Z) (u : Comparison L R (paired P Q F))
    [LocallyPathConnectedSpace A.Obj] [LocallyPathConnectedSpace B.Obj]

def along :
    CategoryTheory.Functor.uncurry.obj
      (Uniformization.Normal.Slices.family (ChartMaps.coordinate A B) L.induced).flip ⋙ R.induced ≅
      (P.induced.prod Q.induced) ⋙ F.induced :=
  CategoryTheory.Functor.isoWhiskerRight (separate (ChartMaps.coordinate A B) L.induced)
    R.induced ≪≫ CategoryTheory.Functor.isoWhiskerLeft (ChartMaps.coordinate A B).induced
      u.induced ≪≫ pairedIso P Q F

def across :
    let S := Uniformization.Normal.Slices.family (ChartMaps.coordinate A B) L.induced
    CategoryTheory.Functor.uncurry.obj (One.joint S).flip ⋙ One.out Z ⋙ R.induced ≅
      ((One.out A ⋙ P.induced).prod (One.out B ⋙ Q.induced)) ⋙ F.induced :=
  CategoryTheory.Functor.isoWhiskerRight
    (One.distribute (Uniformization.Normal.Slices.family (ChartMaps.coordinate A B) L.induced))
    R.induced ≪≫ CategoryTheory.Functor.isoWhiskerLeft ((One.out A).prod (One.out B))
      (along P Q R F L u)

end Composite

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
