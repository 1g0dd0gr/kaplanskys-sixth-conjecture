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

public import LeanK6.Moduli.RootStacks.Permutations.Local
public import LeanK6.Moduli.RootStacks.Permutations.Parts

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

namespace Stack
variable {A D Z : Stack.{u,v}} {f : A.Map D Z} {i : A.geo.I} {j : D.geo.I}

theorem swap_target (R : Model f i j) (S : Model (swap f) j i) : R.k = S.k := by
  obtain ⟨a⟩ := A.geo.inhabited i
  obtain ⟨b⟩ := D.geo.inhabited j
  obtain ⟨p,h⟩ := R.cover.surj (Morphism.base (A.part i) (D.part j) (a,b))
  obtain ⟨q,k⟩ := S.cover.surj (Morphism.base (D.part j) (A.part i) (b,a))
  exact Z.geo.disjoint _ _ (R.cover.z.map p) (S.cover.z.map q)
    (R.cover.iso.app p ≫ Switch.component (A.onAlgebras D Z f)
      (A.chart i).atlas (D.chart j).atlas _ _ (Switch.relates h.symm k.symm) ≫
        inv (S.cover.iso.app q))

def swapLocal (R : Model f i j) (S : Model (swap f) j i) :
    localFamily R ⟶ (localFamily S).flip := by
  have h := swap_target R S
  obtain ⟨k,R⟩ := R
  obtain ⟨l,S⟩ := S
  change k = l at h
  subst l
  exact CategoryTheory.Functor.whiskerRight
    (Switch.localCompare (A.onAlgebras D Z f) (A.chart i) (D.chart j) (Z.chart k)
      R S (A.geo.kahler i) (D.geo.kahler j))
    ((CategoryTheory.Functor.whiskeringRight _ _ _).obj (Z.dm.includePart k))

def swapComparison (f : A.Map D Z) : (present f).family ⟶ (present (swap f)).family.flip :=
  Switch.assemble A.dm.charts D.dm.charts Z.dm.charts
    (present f).target (present f).parts (present (swap f)).target (present (swap f)).parts
    (fun i j => swapLocal (model f i j) (model (swap f) j i))

end Stack

end LeanK6.Divisibility.Algebraic.Fibered
end
