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

public import LeanK6.Moduli.Stacks.Uniformization.Morphisms
public import LeanK6.Moduli.Stacks.Uniformization.Components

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
variable (D : Normal A)

def canonical : Representatives A.Orb := ((origins A).cover D).canonical

theorem normalized (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H) :
    Normalized E (D.canonical.lift E s a) := (((origins A).cover D).harmonic E s a).1

theorem regular (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H)
    (x : A.Obj) {z : D.E} (m : z ∈ ball 0 (D.r x)) :
    (chart (A:=A) (D.c x)).RegularAt E (D.canonical.lift E s a) z :=
  ((D.coordinate ((origins A).start (A.vertex x)) m).some.form E _ (D.normalized E s a)
    ((((origins A).cover D).harmonic E s a).2 (region (A.vertex x)))).1

variable {D} {K : Normal B} {F G : A.Orb ⥤ B.Orb}

theorem Analytic.realizes (h : D.Analytic K F) (U : Origins A) (V : Origins B) :
    Decomposition.Realizes (U.charts D) (V.charts K) F := by
  intro i
  exact ⟨region (F.obj (U.atRegion i)),⟨h.realize (V.start (F.obj (U.atRegion i)))⟩⟩

theorem Analytic.admissible (h : D.Analytic K F) :
    D.canonical.Admissible K.canonical F :=
  ((origins A).cover D).admissible ((origins B).cover K) h.charted (h.realizes _ _)

theorem self (D : Normal A) : D.Analytic D (𝟭 A.Orb) := by
  refine ⟨Charted.id _,fun y => ⟨y,𝟙 _,id,rfl,contDiffAt_id,Eventually.of_forall ?_⟩⟩
  intro z
  refine ⟨𝟙 _,?_⟩
  change D.leg y z ≫ A.jump (𝟙 _) = 𝟙 _ ≫ D.leg y z
  erw [A.jump_id,Category.comp_id]

theorem independent (D : Normal A) (U V : Origins A)
    (E : LocalSystem A.Orb) (ss : E.Semisimple) (a : E.H) :
    (U.cover D).canonical.lift E ss a = (V.cover D).canonical.lift E ss a := by
  obtain ⟨w,rfl⟩ := E.class_surjective a
  exact ((U.cover D).admissible (V.cover D) D.self.charted (D.self.realizes U V)).pull E ss (E.classOf w)

theorem transport (h : D.Analytic K F)
    (k : D.Analytic K G) (α : F ⟶ G) (E : LocalSystem B.Orb) (ss : E.Semisimple) (a : E.H)
    (p : A.Obj) {z : D.E} (m : z ∈ ball 0 (D.r p)) (v : D.E) :
    ((chart (A:=A) (D.c p)).map G).form E (K.canonical.lift E ss a) z v =
      E.parallel (α.app (A.vertex (D.c p z)))
        (((chart (A:=A) (D.c p)).map F).form E (K.canonical.lift E ss a) z v) :=
  ((origins A).cover D).along ((origins B).cover K) h.charted k.charted
    (h.realizes _ _) (k.realizes _ _) α E ss a (i:=region (A.vertex p))
    (D.coordinate ((origins A).start (A.vertex p)) m).some v

end Normal

end LeanK6.Divisibility.Uniformization
end

