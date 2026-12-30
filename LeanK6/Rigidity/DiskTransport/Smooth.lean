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

public import LeanK6.Rigidity.DiskTransport.Collapse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

theorem smooth_iff (x : Stable m r) :
    x ∈ Set.range Roots.toStable ↔
      ∀ S ∈ (reconstruct x).vertices, S = Finset.univ := by
  let T := reconstruct x
  have e : T.coord = project x := reconstruct_coord x
  constructor
  · rintro ⟨z,rfl⟩ S v
    obtain ⟨i,j,h⟩ := T.at_vertex v
    rw [← h.domain,e]
    ext k
    simp only [mem_support,project_open,Finset.mem_univ,iff_true]
    exact OnePoint.coe_ne_infty _
  intro h
  have fork {i j : Fin m} (a : i ≠ j) : T.Fork Finset.univ i j := by
    have q := T.fork a
    rw [show T.join i j = Finset.univ from h _ q.vertex] at q
    exact q
  obtain ⟨z,hz⟩ := project_conf r (T.point Finset.univ) (fun _ _ d => by
    by_contra a
    exact (fork a).split d)
  have b : project z.toStable = project x := by
    rw [hz,← e]
    funext i k j
    by_cases a : i = j
    · subst j
      simp [Moduli.normalize]
    exact ((fork a).finite (Finset.mem_univ _)).symm
  obtain ⟨g,hg⟩ := orbit_iff.mpr (same_curve.mpr b)
  obtain ⟨u,rfl⟩ := phases_onto g
  refine ⟨u.1.val • z,?_⟩
  rw [Roots.smul_stable,← hg]
  exact Subtype.ext (phases_action u z.toStable).symm

variable {C : Tree m} {x : Stable m r} (c : Moduli.Chart C x) (hm : 2 ≤ m)

theorem chart_smooth (y : c.U) :
    y.val ∈ Set.range Roots.toStable ↔ ∀ V, (c.param hm y).val.2 V ≠ 0 := by
  rw [smooth_iff]
  constructor
  · exact fun h V e => V.property (h _ ((c.param_divisor hm y V).mp e))
  intro h S v
  by_contra ne
  have i : (reconstruct y.val).vertices ⊆ C.vertices := c.small (c.sub y.property)
  let V : C.Node := ⟨⟨S,i v⟩,ne⟩
  exact h V ((c.param_divisor hm y V).mpr v)

def enter (p : c.domain) : c.U := (c.param hm).symm p

theorem enter_val (p : c.domain) :
    (c.param hm (enter c hm p)).val = p.val :=
  congrArg Subtype.val ((c.param hm).apply_symm_apply p)

theorem enter_smooth {p : c.domain} (h : ∀ V, p.val.2 V ≠ 0) :
    (enter c hm p).val ∈ Set.range Roots.toStable := by
  rw [chart_smooth c hm,enter_val]
  exact h

theorem enter_power (p : c.domain) (V : C.Node) :
    C.normals (forget (enter c hm p).val) V = p.val.2 V ^ r := by
  rw [← c.param_power hm,enter_val]

theorem enter_center {p : c.domain} (e : p.val = Moduli.Chart.origin C) :
    (enter c hm p).val = x := by
  have q : enter c hm p = ⟨x,c.center⟩ := by
    apply (c.param hm).injective
    exact Subtype.ext ((enter_val c hm p).trans (e.trans (c.param_center hm).symm))
  rw [q]

theorem enter_change (a : C.Flags r) {p q : c.domain}
    (e : Moduli.Chart.adjust a p.val = q.val) :
    rotate (C.includeFlags r hm a) (enter c hm p).val = (enter c hm q).val := by
  let z : c.U := ⟨rotate (C.includeFlags r hm a) (enter c hm p).val,
    c.stable _ (c.include_fix hm a) _ (enter c hm p).property⟩
  suffices z = enter c hm q from congrArg Subtype.val this
  apply (c.param hm).injective
  apply Subtype.ext
  rw [show (c.param hm z).val = _ from c.param_equivariant hm a (enter c hm p),
    enter_val,enter_val]
  exact e

end LeanK6.Divisibility.RootForms.Collar
end
