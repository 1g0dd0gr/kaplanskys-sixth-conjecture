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

public import LeanK6.Moduli.Stacks.Presentations.Bisections
public import LeanK6.Moduli.Stacks.Linearization.Basic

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

abbrev V := CoordSpace X.dim

abbrev Charts := ∀ p : X.U.C, LocalChart X.U X.dim p

variable {X} (c : X.Charts) (p q : X.U.C) (r : X.R.C)

def move (y : X.V) : X.V :=
  (c p).coord (X.localAction r ((c q).e y)).val

def Inside (y : X.V) : Prop :=
  y ∈ (c q).e.source ∧ (c q).e y ∈ (X.branch r).e.target ∧
    X.localAction r ((c q).e y) ∈ (c p).e.target

variable {p q r} {x y : X.V}

theorem through (hx : x ∈ (c p).e.source) (hy : y ∈ (c q).e.source)
    (hs : X.s.map r = (c p).e x) (ht : X.t.map r = (c q).e y) :
    Inside c p q r y := by
  refine ⟨hy, ht ▸ (X.branch r).target,?_⟩
  change X.s.map (X.sectionAt r ((c q).e y)) ∈ _
  rw [← ht,X.sectionAt_self,hs]
  exact (c p).e.map_source hx

theorem move_point (hx : x ∈ (c p).e.source)
    (hs : X.s.map r = (c p).e x) (ht : X.t.map r = (c q).e y) :
    move c p q r y = x := by
  unfold move localAction
  rw [← ht,Function.comp_apply,X.sectionAt_self,hs]
  exact (c p).inverse hx

namespace Inside

variable {c}

theorem hits (h : Inside c p q r y) :
    X.t.map (X.sectionAt r ((c q).e y)) = (c q).e y := (X.branch r).right h.2.1

theorem reaches (h : Inside c p q r y) :
    move c p q r y ∈ (c p).e.source := by
  unfold move
  rw [← (c p).coord_eq _ h.2.2]
  exact (c p).e.map_target h.2.2

theorem read_move (h : Inside c p q r y) :
    (c p).e (move c p q r y) = X.localAction r ((c q).e y) :=
  (c p).recover h.2.2

theorem section_continuous (h : Inside c p q r y) :
    ContinuousAt (fun z => X.sectionAt r ((c q).e z)) y :=
  ((X.branch r).e.symm.continuousAt h.2.1).comp ((c q).e.continuousAt h.1)

theorem nearby (h : Inside c p q r y) :
    ∀ᶠ z in 𝓝 y, Inside c p q r z := by
  have u := (c q).e.continuousAt h.1
  have v := X.s.continuous.continuousAt.comp h.section_continuous
  filter_upwards [(c q).e.open_source.mem_nhds h.1,
    u ((X.branch r).e.open_target.mem_nhds h.2.1),
    v ((c p).e.open_target.mem_nhds h.2.2)] with z a b d
  exact ⟨a,b,d⟩

theorem section_hol (h : Inside c p q r y) :
    ContDiffAt ℂ ∞ (fun z => (X.sectionAt r ((c q).e z)).val) y := by
  refine (((X.branch r).smooth _ h.2.1).comp y ((c q).analytic h.1)).congr_of_eventuallyEq ?_
  filter_upwards [h.nearby] with z hz
  exact (X.branch r).eq _ hz.2.1

theorem hol (h : Inside c p q r y) : ContDiffAt ℂ ∞ (move c p q r) y :=
  ((c p).coord_smooth _ h.2.2).comp y (X.s.contDiff.contDiffAt.comp y h.section_hol)

theorem same_germ (h : Inside c p q r y) :
    move c p q (X.sectionAt r ((c q).e y)) =ᶠ[𝓝 y] move c p q r := by
  have e := X.local_unique (g:=(c q).e) h.section_continuous.tendsto
    (h.nearby.mono (fun _ hx => hx.hits))
  filter_upwards [e] with z hz
  exact congrArg (fun a => (c p).coord (X.s.map a).val) hz

end Inside

abbrev Tensor (X : Presentation) := X.U.C → X.V → X.V →L[ℂ] X.V

def Compatible (a : X.Tensor) : Prop :=
  ∀ p q r y, Inside c p q r y →
    a p (move c p q r y) = Linearization.transform (fderiv ℂ (move c p q r) y) (a q y)

def Invariant (a : X.Tensor) : Prop :=
  ∀ p q r x y, x ∈ (c p).e.source → y ∈ (c q).e.source →
    X.s.map r = (c p).e x → X.t.map r = (c q).e y →
    a p x = Linearization.transform (fderiv ℂ (move c p q r) y) (a q y)

theorem invariant_iff (a : X.Tensor) : Invariant c a ↔ Compatible c a := by
  constructor
  · intro h u v b z hz
    have e := h _ _ _ _ _ hz.reaches hz.1 hz.read_move.symm hz.hits
    rw [hz.same_germ.fderiv_eq] at e
    exact e
  · intro h u v b x y hx hy hs ht
    have e := h _ _ _ _ (through c hx hy hs ht)
    rw [move_point c hx hs ht] at e
    exact e

end LeanK6.Divisibility.Algebraic.Presentation
end
