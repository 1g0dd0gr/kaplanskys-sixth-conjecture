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

public import LeanK6.Moduli.Stacks.LocalCharts.Maps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Presentations
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

section
variable {X : Type} [Groupoid.{0} X]
    {F G U V : X ⥤ B.Orb} (α : F ⟶ G)
    (u : ChartIso U F) (v : ChartIso V G) (β : U ⟶ V)
    (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)

include n in
theorem via_iso {x y : X} (p : x ⟶ y) :
    b.val _ _ (F.map p) = E.parallel (u.arrows.app x) (b.val _ _ (U.map p)) :=
  congrArg (fun t => t.val x y p) (u.cocycle E b n)

include n in
theorem change_transport {x y : X} (p : x ⟶ y)
    (square : β.app x ≫ v.arrows.app x = u.arrows.app x ≫ α.app x)
    (h : b.val _ _ (V.map p) = E.parallel (β.app x) (b.val _ _ (U.map p))) :
    b.val _ _ (G.map p) = E.parallel (α.app x) (b.val _ _ (F.map p)) := by
  rw [via_iso u E b n p, via_iso v E b n p,h,← E.parallel_comp,← E.parallel_comp,square]

end

variable {N : Orbifold.Atlas} {X : Type} [Groupoid.{0} X]
    {S : B.Orb ⥤ N.Orb} {T : N.Orb ⥤ B.Orb}

def conjugate (J : A.Orb ⥤ X) (F : X ⥤ B.Orb) (S : B.Orb ⥤ N.Orb) := J ⋙ F ⋙ S

def conjugatePath (J : A.Orb ⥤ X) {F G : X ⥤ B.Orb} (α : F ⟶ G) (S : B.Orb ⥤ N.Orb) :
    conjugate J F S ⟶ conjugate J G S where
  app x := S.map (α.app (J.obj x))
  naturality {x y} p := by
    simpa only [Functor.comp_map,Functor.map_comp,conjugate] using
      congrArg S.map (α.naturality (J.map p))

variable {F G : C.Orb ⥤ B.Orb} {i : C.Orb ⥤ A.Orb} {j : A.Orb ⥤ C.Orb}
    (source : ChartIso (i ⋙ j) (𝟭 _)) (target : ChartIso (S ⋙ T) (𝟭 _))
    (hf : Charted F) (hg : Charted G)

def conjugateIso (hf : Charted F) : ChartIso (i ⋙ conjugate j F S ⋙ T) F :=
  compose (before (i ⋙ j ⋙ F) target) (after source hf)

theorem triangle (α : F ⟶ G) (x : C.Orb) :
    T.map (S.map (α.app (j.obj (i.obj x)))) ≫ (conjugateIso source target hg).arrows.app x =
      (conjugateIso source target hf).arrows.app x ≫ α.app x := by
  change T.map (S.map (α.app _)) ≫ target.arrows.app _ ≫ G.map (source.arrows.app x) =
    (target.arrows.app _ ≫ F.map (source.arrows.app x)) ≫ α.app x
  have h := target.arrows.naturality (α.app (j.obj (i.obj x)))
  change T.map (S.map _) ≫ _ = _ ≫ α.app _ at h
  have k := α.naturality (source.arrows.app x)
  erw [← Category.assoc,h,Category.assoc,Category.assoc,k]
  rfl

theorem pull_parallel (E : LocalSystem B.Orb) (T : N.Orb ⥤ B.Orb)
    {x y : N.Orb} (g : x ⟶ y) (v : (E.pull T).fiber x) :
    (E.pull T).parallel g v = E.parallel (T.map g) v := by
  apply (E.parallel (T.map g)).symm.injective
  exact ((E.pull T).T_parallel g v).trans (E.T_parallel _ v).symm

include source target hf hg in
theorem recover_transport (α : F ⟶ G) (E : LocalSystem B.Orb) (b : E.Z) (n : Normalized E b)
    {x y : C.Orb} (p : x ⟶ y)
    (h : (E.pullZ T b).val _ _ ((conjugate j G S).map (i.map p)) =
      (E.pull T).parallel ((conjugatePath j α S).app (i.obj x))
        ((E.pullZ T b).val _ _ ((conjugate j F S).map (i.map p)))) :
    b.val _ _ (G.map p) = E.parallel (α.app x) (b.val _ _ (F.map p)) :=
  change_transport α (conjugateIso source target hf) (conjugateIso source target hg)
    (Functor.whiskerLeft i (Functor.whiskerRight (conjugatePath j α S) T))
    E b n p (triangle source target hf hg α x) (h.trans (pull_parallel E T _ _))

end LeanK6.Divisibility.Presentations
end

