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

public import LeanK6.LinkInvariants.RadialProjection.Nearby

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

variable {Y : I → Event m → ℝ}

theorem all_pairs (h : Thin b ε es) (w : Follows l F (arc b ε)) (r : Tracks l F (arc b ε))
    (j : ∀ᶠ i in l, Joined g (F i)) (z : Located l F b ε es Y) (ne : A ≠ B) :
    ∀ᶠ i in l, ∀ t, Meet (F i) A B t → Account es (Y i) A B t := by
  let Q (i : I) (p : ℝ × ℝ) := p.1 ∈ core → p.2 ∈ core →
    SameXY (F i A p.1) (F i B p.2) → Account es (Y i) A B (F i A p.1 1)
  have t : ∀ᶠ i in l, ∀ p ∈ band ×ˢ band, Q i p := by
    apply compact_uniform (isCompact_Icc.prod isCompact_Icc)
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    exact account_near h w r j z tendsto_fst
      (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
      (continuous_snd.continuousAt.tendsto.comp tendsto_snd) hs ht ne
  filter_upwards [t,w.approx] with i q hi u k
  have s := hi.present k.first
  have t := hi.present k.second
  have d := q (pick (F i) A u,pick (F i) B u)
    ⟨Ioo_subset_Icc_self s.1,Ioo_subset_Icc_self t.1⟩ s.1 t.1 ⟨k.tie,s.2.trans t.2.symm⟩
  exact s.2 ▸ (show Account es (Y i) A B (atY (F i) A u 1) from d)

theorem no_extras (h : Thin b ε es) (w : Follows l F (arc b ε)) (r : Tracks l F (arc b ε))
    (j : ∀ᶠ i in l, Joined g (F i)) (z : Located l F b ε es Y) :
    ∀ᶠ i in l, ∀ A B, A ≠ B → ∀ t, Meet (F i) A B t → Account es (Y i) A B t := by
  refine eventually_all.mpr fun A => eventually_all.mpr fun B => ?_
  by_cases ne : A = B
  · exact Eventually.of_forall fun _ e => (e ne).elim
  exact (all_pairs h w r j z ne).mono fun _ t _ => t

theorem mark_order (h : Thin b ε es) (z : Located l F b ε es Y) :
    ∀ᶠ i in l, es.Pairwise (fun e f => Y i e < Y i f) := by
  simp only [List.pairwise_iff_get]
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases u : i < j
  · exact ((z.tends _ (List.get_mem es i)).eventually_lt (z.tends _ (List.get_mem es j))
      (List.pairwise_iff_get.mp h.order i j u)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ a => (u a).elim

end LeanK6.Divisibility.Radial
end

