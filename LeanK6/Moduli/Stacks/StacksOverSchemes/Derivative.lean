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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.PushJet
public import LeanK6.Moduli.Stacks.StacksOverSchemes.JetValue
public import LeanK6.Moduli.Stacks.Presentations.CentreBranch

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

namespace PairMap

variable {X Y Z : Space.{u,v}} {A D B : Presentation} (F : PairMap X Y Z)
    (a : Chart A X) (b : Chart D Y) (c : Chart B Z)
    (R : Cover c.atlas (F.pair a.atlas b.atlas) (A.dim + D.dim))
    (kA : ClosedHermitianForm A) (kB : ClosedHermitianForm B) (x : A.Obj) (d : D.Obj)
    {u : X.fiber ℂ} {t : Y.fiber ℂ}
    (e : a.atlas.obj (A.point x) ⟶ u) (s : b.atlas.obj (D.point d) ⟶ t)

theorem derivative (g : (F.present a b c R).LocalGerm kA kB x d) (h : g.Anchored)
    (v : A.V) :
    F.pushJet (a.deform e (kA.jetEquiv x v)) (Deformation.zero t) =
      c.deform (F.relate a b c R (x,d) ≫ (F.map ℂ).map (e ×ₘ s))
        (kB.jetEquiv ((F.present a b c R).value x d) (fderiv ℂ g.φ 0 v)) := by
  let m := F.present a b c R
  obtain ⟨w,ht,hp,hz⟩ := m.germ_jet kA kB x d g h v
  have j := F.pushJet_deform a b c R (kA.jetEquiv x v)
    (Infinitesimal.zero (D.point d)) e s w hp (F.chosen a b c R (x,d)) ht (F.chosen_eq a b c R (x,d))
  rw [← b.deform_zero s]
  refine j.trans ?_
  rw [← Category.assoc]
  exact congrArg (c.deform _) (Subtype.ext hz)

end PairMap


end LeanK6.Divisibility.Algebraic.Fibered
end
