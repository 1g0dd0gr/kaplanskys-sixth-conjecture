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

public import LeanK6.Moduli.Stacks.Presentations.SliceJet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Morphism
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000

open Formal

variable {A D Z : Presentation} (f : Morphism A D Z)
    (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (kZ : ClosedHermitianForm Z) (x : A.Obj) (d : D.Obj)

abbrev LocalGerm :=
  LocalMap.Germ kA.normal kZ.normal f.localMap ((coordinate A.atlas D.atlas).left d)
    (A.atlas.vertex x)

theorem germ_graph (g : f.LocalGerm kA kZ x d) (h : g.Anchored) :
    (fun z => f.z.map (f.through kA x d z)) =ᶠ[𝓝 0]
      (fun z => Z.point (kZ.normal.c (f.value x d) (g.φ z))) := by
  have hi : g.i = (x,d) := h.index
  have hy : g.y = Z.atlas.vertex (f.value x d) := h.target
  filter_upwards [g.near] with z hz
  obtain ⟨e,_⟩ := h.graph z hz
  have u : Z.point (f.localMap.obj g.i ⟨param kA x d z,g.inside hz⟩) =
      Z.point (kZ.normal.coord g.y (g.φ z)) := congrArg Z.point e
  rw [hy] at u
  change f.z.map ((f.branch g.i).e.symm (base A D (param kA x d z))) = _ at u
  rw [hi] at u
  exact u

theorem germ_jet (g : f.LocalGerm kA kZ x d) (h : g.Anchored) (v : A.V) :
    ∃ w : f.W.Pt (DualNumber ℂ),
      Affine.push π w = f.centreLift (x,d) ∧
      f.p.app w = Affine.pair (kA.jetEquiv x v).val
        (Affine.push (Algebra.ofId ℂ (DualNumber ℂ)) (D.point d)) ∧
      f.z.app w = (kZ.jetEquiv (f.value x d) (fderiv ℂ g.φ 0 v)).val := by
  obtain ⟨w,j⟩ := Affine.HasJet.exists_of_diff (q := f.through kA x d)
    (f.through_diff kA x d) v
  refine ⟨w,j.start.trans (f.through_zero kA x d),?_,?_⟩
  · have p : (fun z => f.p.map (f.through kA x d z)) =ᶠ[𝓝 0]
        fun z => Affine.pair (A.point (kA.normal.c x z)) (D.point d) := by
      filter_upwards [f.in_domain kA x d] with z hz
      exact (f.branch (x,d)).right (f.inside hz)
    exact ((j.regular f.p).congr p).pair_unique (kA.coord_jet x v) (.fixed _ _)
  · exact ((j.regular f.z).congr (f.germ_graph kA kZ x d g h)).unique
      (.comp (g.hol.differentiableAt (by simp)) g.centred (kZ.coord_jet _ _))

end LeanK6.Divisibility.Algebraic.Morphism
end
