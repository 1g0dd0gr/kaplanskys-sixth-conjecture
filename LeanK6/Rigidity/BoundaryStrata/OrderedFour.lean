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

public import LeanK6.Rigidity.BoundaryStrata.Partition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Strata
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold
open scoped Classical

variable {m r : ℕ} [NeZero r]
variable {n : ℕ} {β : ℕ → ℕ}

theorem Blocks.transfer {C D : Tree n} {V : C.Vertex} (q : Blocks β m C V) (e : C.coord = D.coord) :
    ∃ W : D.Vertex, Blocks β m D W := by
  obtain ⟨a,b,ha,h⟩ := (Tree.iso_of_coord e).affine V.val V.property
  let W : D.Vertex := ⟨V.val,(Tree.same_vertices e) ▸ V.property⟩
  refine ⟨W,q.span,?_⟩
  intro j hj
  obtain ⟨i,hi,vi,l⟩ := q.labels j hj
  refine ⟨i,hi,vi,fun k => ?_⟩
  rw [← l k,Tree.branch,Tree.branch,Finset.mem_filter,Finset.mem_filter]
  change k ∈ V.val ∧ D.point V.val k = D.point V.val i ↔ _
  apply and_congr_right
  intro hk
  rw [h k hk,h i vi,add_left_inj,mul_right_inj' ha]

def orderedFour (β : ℕ → ℕ) (x : Labelled n r) : Prop :=
  ∃ (C : Tree n) (V : C.Vertex), Moduli.project x.proj = C.coord ∧ splits β 3 V ∧
    valence V = 4 ∧ ∀ W : C.Vertex, W ≠ V → valence W = 3

theorem ordered_of_grouped {x : Labelled n r} (h : Cuts β 3 n) (hz : β 0 = 0)
    (last : β 4 = n+1) (p : freedom x 1) (q : grouped β 3 x) : orderedFour β x := by
  obtain ⟨C,e,V,hv,other⟩ := four_of_one p
  obtain ⟨D,U,k,g⟩ := q
  obtain ⟨W,w⟩ := g.transfer (k.symm.trans e)
  have a := w.splits h hz last
  have eq : W = V := by
    by_contra ne
    exact (by decide : (3:ℕ) ≠ 4) ((other W ne).symm.trans a.valence)
  subst W
  exact ⟨C,V,e,a,hv,other⟩

end LeanK6.Divisibility.RootForms.Strata
end
