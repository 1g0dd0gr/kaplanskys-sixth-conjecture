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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.TwoOpens

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {K : Type} [CommRing K]

namespace TwoOpens
variable {A B C : TwoOpens K} {i : Face A B} {j : Face A C}

theorem Face.matching (k : Face A B) (h : Acyclic B.l B.r)
    {u : A.U} {v : A.V} (e : A.l u = A.r v) :
    ∃ a : K, k.u u = algebraMap K B.U a ∧ k.v v = algebraMap K B.V a := by
  apply h.constants
  rw [← k.left, ← k.right, e]

theorem Seam.constant (n : Seam i j) (hb : Acyclic B.l B.r) (hc : Acyclic C.l C.r)
    (u : A.U) (v : A.V) (e : A.l u = A.r v) :
    ∃ a : K, u = algebraMap K A.U a ∧ v = algebraMap K A.V a := by
  obtain ⟨a,ub,vb⟩ := i.matching hb e
  obtain ⟨a',uc,vc⟩ := j.matching hc e
  have eq := n.agree u
  rw [ub, uc, n.b.commutes, n.c.commutes] at eq
  change a = a' at eq
  subst a'
  exact ⟨a, n.jointU _ _ (ub.trans (i.u.commutes a).symm) (uc.trans (j.u.commutes a).symm),
    n.jointV _ _ (vb.trans (i.v.commutes a).symm) (vc.trans (j.v.commutes a).symm)⟩

theorem Seam.difference (n : Seam i j) (w : A.W) {ub : B.U} {uc : C.U} {vb : B.V} {vc : C.V}
    (e : n.b ub = n.c uc) (eb : B.r vb = B.l ub + i.w w) (ec : C.r vc = C.l uc + j.w w) :
    ∃ u v, A.r v = A.l u + w := by
  obtain ⟨u,hub,huc⟩ := n.liftU ub uc e
  obtain ⟨v,hvb,hvc⟩ := n.liftV vb vc (by
    intro p q ep eq ew
    rw [eb,ec,map_add,map_add,ep,eq,ew,e])
  refine ⟨u, v, n.jointW _ _ ?_ ?_⟩
  · rw [i.right, map_add, i.left, hvb, hub, eb]
  · rw [j.right, map_add, j.left, hvc, huc, ec]

theorem Seam.paste (n : Seam i j) (hb : Acyclic B.l B.r) (hc : Acyclic C.l C.r) :
    Acyclic A.l A.r where
  constants := n.constant hb hc
  coboundary w := by
    obtain ⟨ub,vb,eb⟩ := hb.coboundary (i.w w)
    obtain ⟨uc,vc,ec⟩ := hc.coboundary (j.w w)
    let a := n.b ub - n.c uc
    refine n.difference w (ub := ub) (uc := uc + algebraMap K C.U a)
      (vc := vc + algebraMap K C.V a) ?_ eb ?_
    · rw [map_add, n.c.commutes]
      exact (add_sub_cancel _ _).symm
    · rw [map_add, map_add, C.l.commutes, C.r.commutes, ec, add_right_comm]

end TwoOpens

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
