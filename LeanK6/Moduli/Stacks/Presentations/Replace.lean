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

public import LeanK6.Moduli.Stacks.Presentations.Coordinates
public import LeanK6.Moduli.Stacks.Presentations.OpenChange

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

variable {X} (c : X.Charts) {a : X.Tensor}
    (B : ∀ p, Linearization.Chart (a p)) (p q : X.U.C)

def replace : X.Charts := fun p =>
  { e := (B p).change.trans (c p).e
    source := ⟨(B p).change_zero,show (B p).backward 0 ∈ (c p).e.source by
      rw [(B p).backward_zero]; exact (c p).source⟩
    centre := by
      change (c p).e ((B p).backward 0) = p
      rw [(B p).backward_zero,(c p).centre]
    smooth := by
      intro z hz
      exact (((c p).analytic hz.2).comp z ((B p).inner hz.1.1).1).contDiffWithinAt
    coord := (B p).forward ∘ (c p).coord
    coord_smooth := by
      intro x hx
      have h : (c p).e.symm x ∈ (B p).change.target := hx.2
      rw [(c p).coord_eq _ hx.1] at h
      exact ((B p).outer h.1).1.comp _ ((c p).coord_smooth _ hx.1)
    coord_eq := by
      intro x hx
      exact congrArg (B p).forward ((c p).coord_eq _ hx.1) }

def update : X.Tensor := fun x => (B x).metric

theorem move_replace (r : X.R.C) :
    move (replace c B) p q r = (B p).forward ∘ move c p q r ∘ (B q).backward := rfl

theorem compatible_replace (h : Compatible c a) : Compatible (replace c B) (update B) := by
  intro p q r y k
  have hy : y ∈ (B q).change.source := k.1.1
  have hx : Inside c p q r ((B q).backward y) := ⟨k.1.2,k.2.1,k.2.2.1⟩
  have hu : (c p).e.symm (X.localAction r ((c q).e ((B q).backward y))) ∈
      (B p).change.target := k.2.2.2
  rw [(c p).coord_eq _ hx.2.2] at hu
  have hv : move c p q r ((B q).backward y) ∈ (B p).outerSet := hu.1
  have u := (B p).outer hv
  have v := (B q).inner hy.1
  have f := u.1.differentiableAt (by simp)
  have g := hx.hol.differentiableAt (by simp)
  have b := v.1.differentiableAt (by simp)
  rw [move_replace, fderiv_comp y f (g.comp y b), fderiv_comp y g b,
    Linearization.transform_comp, Linearization.transform_comp]
  change (B p).metric ((B p).forward (move c p q r ((B q).backward y))) = _
  rw [u.2.2,h _ _ _ _ hx,v.2.2]
  rfl

end LeanK6.Divisibility.Algebraic.Presentation
end
