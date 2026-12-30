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

public import LeanK6.Rigidity.BoundaryForms.Tangent
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600


open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootTransfer
open Cochain Moduli RootForms
open scoped RealInnerProductSpace CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal

variable {D : Type} [Groupoid.{0} D] {m n t s a r : ℕ} [NeZero r]
  {hm : 2 ≤ m} {hn : 2 ≤ n}

def Axis (hm : 2 ≤ m) (U : (rootAtlas m r).Orb × D ⥤ (rootAtlas n r).Orb) : Prop :=
  ∀ {d d' : D} (γ : d ⟶ d') (E : LocalSystem (rootAtlas n r).Orb) (_ : E.Semisimple)
    (b : E.H) (p : Labelled m r) (v : (stack r hm).K.E),
    atLift hm (E.pull (atPoint U d')) (E.pullH (atPoint U d') b) p v =
      E.parallel ((alongPath U γ).app (rootPoint p.proj))
        (atLift hm (E.pull (atPoint U d)) (E.pullH (atPoint U d) b) p v)

abbrev reverse (J : Join t s n a) (r : ℕ) [NeZero r] :
    (rootAtlas s r).Orb × (rootAtlas t r).Orb ⥤ (rootAtlas n r).Orb :=
  (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ (rootClutch J r).induced

end LeanK6.Divisibility.RootTransfer
end
