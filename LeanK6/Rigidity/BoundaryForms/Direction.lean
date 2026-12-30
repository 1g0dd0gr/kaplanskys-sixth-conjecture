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

public import LeanK6.Rigidity.BoundaryForms.Pull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

open BoundaryRigidity

variable {m n r : ℕ} [NeZero r] (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb)
    (ss : E.Semisimple) (a : E.H)

theorem model_edge (p q : Labelled m r) :
    ((rootCanonical hm).lift E ss a).val _ _ ((rootModel hm).map (modelEdge p q 1)) =
      lifted hm E a p q p := by
  exact (congrArg (((rootCanonical hm).lift E ss a).val _ _)
    ((root_paths hm p q).eq_symm_apply.mpr (root_model_map hm p q 1))).trans (edge hm E ss a p q)

include ss in
theorem lifted_sub (p x y : Labelled m r) :
    lifted hm E a p x p - lifted hm E a p y p = lifted hm E a p x y :=
  theory.form_sub (stack r hm) _ (Point.split _ (root_model_semisimple hm E ss) (modelPoint p)) _ x y p

namespace Slice

variable {hm} {hn : 2 ≤ n} {f : Twisted m r →* Twisted n r} (F : Slice hm hn f)
    (L : LocalSystem (rootAtlas n r).Orb) (tt : L.Semisimple) (b : L.H)

include tt

theorem lifted_edge (p x : Labelled m r) :
    lifted hn L b (F.lift p) (F.lift x) (F.lift p) =
    L.parallel (F.compare p) (lifted hm (L.pull F.base) (L.pullH F.base b) p x p) := by
  have h := Representatives.along ((root_model_admissible hm).comp F.admissible)
    ((Point.admissible theory (stack r hm) (f := F.chart) F.hol).comp (root_model_admissible hn))
    L tt b F.iso.hom (modelEdge p x 1)
  change ((rootCanonical hn).lift L tt b).val _ _
    ((rootModel hn).map (modelEdge (F.lift p) (F.lift x) (f 1))) =
    L.parallel (F.compare p)
      ((L.pullZ F.base ((rootCanonical hn).lift L tt b)).val _ _ ((rootModel hm).map (modelEdge p x 1))) at h
  rw [map_one,model_edge,← F.admissible.pull] at h
  exact h.trans (congrArg (L.parallel (F.compare p)) (model_edge hm (L.pull F.base)
    (F.admissible.semisimple L tt) (L.pullH F.base b) p x))

theorem lifted_compare (p x y : Labelled m r) :
    lifted hn L b (F.lift p) (F.lift x) (F.lift y) =
    L.parallel (F.compare p) (lifted hm (L.pull F.base) (L.pullH F.base b) p x y) := by
  rw [← lifted_sub hn L tt,← lifted_sub hm (L.pull F.base) (F.admissible.semisimple L tt),
    map_sub,F.lifted_edge L tt b p x,F.lifted_edge L tt b p y]

def direction (p : Labelled m r) : (stack r hm).K.E →L[ℝ] (stack r hn).K.E :=
  Tangent.direction (s:=stack r hm) (t:=stack r hn) (f:=F.lift) F.hol p

theorem derivative_compare (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hn L b (F.lift p) (F.direction p v) =
      L.parallel (F.compare p) (atLift hm (L.pull F.base) (L.pullH F.base b) p v) := by
  let w := fun x y => lifted hn L b (F.lift p) (F.lift x) (F.lift y)
  have h := (regular hn L tt b (F.lift p)).pull (s := stack r hm) (f := F.lift) F.hol
    (w' := w) (fun _ _ => rfl) p v
  exact h.symm.trans ((regular hm (L.pull F.base) (F.admissible.semisimple L tt)
    (L.pullH F.base b) p).map (L.parallel (F.compare p)).toLinearMap (F.lifted_compare L tt b p) p v)

end Slice


end LeanK6.Divisibility.RootForms
end
