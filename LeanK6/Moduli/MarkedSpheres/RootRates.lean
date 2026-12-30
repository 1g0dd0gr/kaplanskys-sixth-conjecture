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

public import LeanK6.Moduli.MarkedSpheres.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
variable {x : E → Stable m r}

theorem root_smooth {f g : E → ℂ} (hf : ContinuousAt f u) (hg : ContDiffAt ℂ ω g u)
    (ne : f u ≠ 0) (eq : ∀ᶠ z in 𝓝 u, f z ^ r = g z) :
    ContDiffAt ℂ ω f u := by
  obtain ⟨d,e,m,-,hd⟩ := exists_branch r ne
  have t : g u ∈ d.target := (e _).trans eq.self_of_nhds ▸ d.map_source m
  apply ((hd _ t).comp u hg).congr_of_eventuallyEq
  filter_upwards [eq,hf.eventually (d.open_source.mem_nhds m)] with z hz h
  rw [Function.comp_apply,← hz,← e,d.left_inv h]

namespace Regular
variable (h : Regular C x u) {A B : Distance m} {U V : C.Vertex}
include h

theorem same_rate (a : C.Fork U.val A.a A.b) (b : C.Fork U.val B.a B.b) :
    ContDiffAt ℂ ω (fun z => A.quotientRoot B (x z)) u := by
  have e := Distance.same_of_forks (A:=A) (B:=B) (Tree.mem_locus.mpr h.vicinity) a b
  refine root_smooth (r:=r) (e.le.continuous.comp (f:=x) h.continuous) (h.quotient_base e.le)
    e.nonzero ?_
  filter_upwards [h.near] with z hz
  exact (Distance.same_of_forks (A:=A) (B:=B) (Tree.mem_locus.mpr hz) a b).le.power

theorem nested_rate (U : C.Vertex) (A : Distance m) (a : C.Fork U.val A.a A.b)
    (b : C.Fork V.val B.a B.b) (le : U.val ⊆ V.val) :
    ContDiffAt ℂ ω (fun z => A.quotientRoot B (x z)) u := by
  by_cases e : U = V
  · subst U
    exact h.same_rate a b
  have lt := ssubset_of_subset_of_ne le (fun e' => e (Subtype.ext e'))
  let S : C.Node := ⟨U,fun g => lt.2 (by rw [g]; exact subset_univ _)⟩
  let T := Tree.axis S
  have sub := C.parent_le S (T:=V) lt
  have up := nested_rate (C.parent S) T.high T.above b sub
  have down := h.same_rate (U:=U) (A:=A) (B:=T.low) a T.below
  apply ((down.mul (h.node S)).mul up).congr_of_eventuallyEq
  filter_upwards [h.near] with z hz
  have p := Tree.mem_locus.mpr hz
  have α := (Distance.same_of_forks (A:=A) (B:=T.low) p a T.below).le
  have β := T.nested p
  have γ := Distance.inside_of_forks (A:=T.high) (B:=B) p T.above b sub
  change _ = A.quotientRoot T.low (x z) * T.parameter (x z) * T.high.quotientRoot B (x z)
  rw [T.formula hz,Distance.chain α β,Distance.chain (α.trans β) γ]
termination_by m - U.val.card
decreasing_by
  have d := card_lt_card (C.parent_above S)
  have k := card_le_univ (C.parent S).val
  rw [Fintype.card_fin] at k
  change m - (C.parent S).val.card < m - U.val.card
  change U.val.card < _ at d
  omega

end Regular

end LeanK6.Divisibility.Moduli
end
