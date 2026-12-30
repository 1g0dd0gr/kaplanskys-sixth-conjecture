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

public import LeanK6.Moduli.Stacks.Uniformization.Restriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable {D : Normal A} {K : Normal B} {F G : A.Orb ⥤ B.Orb}

namespace Slices

variable (D : Normal A) (K : Normal B)
    (M : C.Orb ⥤ A.Orb ⥤ B.Orb) (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H)
    {d d' : C.Orb} (γ : d ⟶ d')
    (f : D.Analytic K (M.obj d)) (g : D.Analytic K (M.obj d'))

def transport : D.Section (E.pull (M.obj d)) ≃ D.Section (E.pull (M.obj d')) :=
  D.along E (M.map γ)

theorem equation_4_1 :
    g.restriction E s a = transport D M E γ (f.restriction E s a) :=
  f.homotopy E s a g (M.map γ)

include f g in
theorem formula (x : A.Orb) (u : Branch D K (M.obj d) x) (w : Branch D K (M.obj d') x) (v : D.E) :
    E.T w.arrow (K.omega E s a w.point (w.tangent v)) =
      E.parallel ((M.map γ).app x) (E.T u.arrow (K.omega E s a u.point (u.tangent v))) := by
  rw [← f.formula E s a u,← g.formula E s a w,equation_4_1 D K M E s a γ f g]
  rfl

def family {R : Orbifold.Atlas} (L : Atlas.Family A C R) (H : R.Orb ⥤ B.Orb) : C.Orb ⥤ A.Orb ⥤ B.Orb where
  obj r := L.horizontal r ⋙ H
  map p := Functor.whiskerRight (L.tracks p) H
  map_id r := by
    ext x
    change H.map ((L.vertical x).map (𝟙 r)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  map_comp {r t u} p q := by
    ext x
    change H.map ((L.vertical x).map (p ≫ q)) =
      H.map ((L.vertical x).map p) ≫ H.map ((L.vertical x).map q)
    rw [Functor.map_comp,Functor.map_comp]

end Slices

end Normal

end LeanK6.Divisibility.Uniformization
end

