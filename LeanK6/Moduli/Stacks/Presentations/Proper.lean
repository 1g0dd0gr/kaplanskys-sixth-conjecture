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

public import LeanK6.Moduli.Stacks.Presentations.Points
public import LeanK6.Moduli.Stacks.EtaleCharts.Branch
public import LeanK6.Moduli.Stacks.Properness.Proper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Presentation
open CategoryTheory Topology Set Filter Metric
open scoped ContDiff Classical

variable (X : Presentation)

def branch (r : X.R.C) : EtaleInverse X.t r :=
  X.target.branch X.arrows X.objects r

def ends (r : X.R.C) := (X.s.map r, X.t.map r)

theorem proper_ends : IsProperMap X.ends := X.diagonal.proper

theorem closed : IsClosed {p : X.atlas.Obj × X.atlas.Obj | Nonempty (p.1 ⟶ p.2)} := by
  have e : {p : X.atlas.Obj × X.atlas.Obj | Nonempty (p.1 ⟶ p.2)} =
      (fun p : X.Obj × X.Obj => (X.point p.1,X.point p.2)) ⁻¹' Set.range X.ends := by
    ext p
    constructor
    · rintro ⟨f⟩
      exact ⟨X.raw f,Prod.ext (X.raw_s f) (X.raw_t f)⟩
    · rintro ⟨a,h⟩
      exact ⟨X.arrow a (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  rw [e]
  exact X.proper_ends.isClosedMap.isClosed_range.preimage
    ((X.point.continuous.comp continuous_fst).prodMk (X.point.continuous.comp continuous_snd))

theorem compact : ∃ K : Set X.atlas.Obj, IsCompact K ∧ ∀ p : X.atlas.Obj,
    ∃ q ∈ K, Nonempty (p ⟶ q) := by
  obtain ⟨S,hS,h⟩ := X.proper.compact
  refine ⟨X.point.symm '' S,hS.image X.point.symm.continuous,fun p => ?_⟩
  obtain ⟨a,e,f⟩ := h (X.point p)
  exact ⟨_,⟨_,f,rfl⟩,⟨X.arrow a e rfl⟩⟩

theorem closed_control {p : X.U.C × X.U.C} {T : Set X.R.C} (h : IsOpen T)
    (k : ∀ r, X.ends r = p → r ∈ T) :
    ∀ᶠ q in 𝓝 p, ∀ r, X.ends r = q → r ∈ T := by
  have u := X.proper_ends.isClosedMap _ h.isClosed_compl
  have e : p ∈ (X.ends '' Tᶜ)ᶜ := fun ⟨r,hr,he⟩ => hr (k r he)
  filter_upwards [u.isOpen_compl.mem_nhds e] with q hq r hr
  exact by_contra fun he => hq ⟨r,he,hr⟩

theorem finite_fiber (p q : X.U.C) :
    {r : X.R.C | X.s.map r = p ∧ X.t.map r = q}.Finite := by
  have e : {r : X.R.C | X.s.map r = p ∧ X.t.map r = q} = X.ends ⁻¹' {(p,q)} := by
    ext r
    exact Prod.mk.injEq _ _ _ _ |>.symm |> eq_iff_iff.mp
  apply IsCompact.finite (by rw [e]; exact X.proper_ends.isCompact_preimage isCompact_singleton)
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro r hr
  let b := X.branch r
  refine ⟨b.e.source,b.e.open_source,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨b.source,hr⟩,?_⟩⟩
  intro a ha
  exact (b.left ha.1).symm.trans ((congrArg b.e.symm (ha.2.2.trans hr.2.symm)).trans b.centre)

instance finiteArrows (x y : X.Obj) : Finite (x ⟶ y) :=
  (X.finite_fiber (X.point x) (X.point y)).to_subtype

end LeanK6.Divisibility.Algebraic.Presentation
end
