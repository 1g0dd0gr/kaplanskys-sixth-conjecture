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

public import LeanK6.Moduli.Stacks.Presentations.Stabilizer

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

abbrev sectionAt (r : X.R.C) : X.U.C → X.R.C := (X.branch r).e.symm

abbrev localAction (r : X.R.C) : X.U.C → X.U.C := X.s.map ∘ X.sectionAt r

theorem neighbourhood (r : X.R.C) : (X.branch r).e.target ∈ 𝓝 (X.t.map r) :=
  (X.branch r).e.open_target.mem_nhds (X.branch r).target

theorem sectionAt_self (r : X.R.C) : X.sectionAt r (X.t.map r) = r :=
  (X.branch r).centre

theorem sectionAt_tendsto (r : X.R.C) :
    Tendsto (X.sectionAt r) (𝓝 (X.t.map r)) (𝓝 r) := by
  have t := ((X.branch r).e.continuousOn_symm.continuousAt (X.neighbourhood r)).tendsto
  rw [(X.branch r).centre] at t
  exact t

theorem local_tendsto (r : X.R.C) :
    Tendsto (X.localAction r) (𝓝 (X.t.map r)) (𝓝 (X.s.map r)) :=
  (X.s.continuous.tendsto r).comp (X.sectionAt_tendsto r)

theorem target_local (r : X.R.C) :
    ∀ᶠ z in 𝓝 (X.t.map r), X.t.map (X.sectionAt r z) = z :=
  (eventually_mem_set.mpr (X.neighbourhood r)).mono fun _ h => (X.branch r).right h

theorem local_unique {T : Type} {l : Filter T} {f : T → X.R.C} {g : T → X.U.C}
    {r : X.R.C} (h : Tendsto f l (𝓝 r)) (a : ∀ᶠ j in l, X.t.map (f j) = g j) :
    ∀ᶠ j in l, X.sectionAt r (g j) = f j := by
  filter_upwards [h.eventually ((X.branch r).e.open_source.eventually_mem (X.branch r).source),a]
    with j hj h'
  exact (congrArg (X.sectionAt r) h'.symm).trans ((X.branch r).left hj)

theorem identity_near (p : X.U.C) :
    ∀ᶠ z in 𝓝 p, X.localAction (X.identity p) z = z := by
  have h := X.local_unique (g:=id) (X.e.continuous.tendsto p) (.of_forall X.rule.te)
  exact h.mono fun z e => (congrArg X.s.map e).trans (X.rule.se z)

theorem compose_near (a b : X.R.C) (h : X.t.map a = X.s.map b) :
    ∀ᶠ z in 𝓝 (X.t.map b),
      X.localAction (X.transport a b h) z = X.localAction a (X.localAction b z) := by
  have g := X.local_tendsto b
  rw [← h] at g
  have hs := g.eventually (X.target_local a)
  have t := X.tendsto_multiply h ((X.sectionAt_tendsto a).comp g) (X.sectionAt_tendsto b) hs
  have e := X.local_unique (g:=id) t (by
    filter_upwards [hs,X.target_local b] with z hz hb
    exact (congrArg X.t.map (X.multiply_of _ _ hz)).trans ((X.stop _ _ _).trans hb))
  filter_upwards [hs,e] with z hz he
  exact (congrArg X.s.map (he.trans (X.multiply_of _ _ hz))).trans (X.start _ _ _)

theorem one_of_branches (p : X.U.C) :
    ∀ᶠ q in 𝓝 (p,p), ∀ a, X.ends a = q → ∃ g : X.Stab p, X.sectionAt g.val q.2 = a := by
  let V := ⋃ g : X.Stab p, (X.branch g.val).e.source
  have hc : ∀ r, X.ends r = (p,p) → r ∈ V := by
    intro r e
    let g : X.Stab p := ⟨r,congrArg Prod.fst e,congrArg Prod.snd e⟩
    exact mem_iUnion.mpr ⟨g,(X.branch g.val).source⟩
  have op : IsOpen V := isOpen_iUnion fun g => (X.branch g.val).e.open_source
  filter_upwards [X.closed_control op hc] with q h a he
  obtain ⟨g,hg⟩ := mem_iUnion.mp (h a he)
  exact ⟨g,(congrArg (X.sectionAt g.val) (congrArg Prod.snd he).symm).trans ((X.branch g.val).left hg)⟩

end LeanK6.Divisibility.Algebraic.Presentation
end
