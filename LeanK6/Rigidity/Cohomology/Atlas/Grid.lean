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

public import LeanK6.Rigidity.Cohomology.Atlas.Transit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Transport is invariant under continuous homotopy rel endpoints.
The proof uses local gauges near both endpoints of each subdivided path,
and a tube lemma for the compact subintervals. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]


namespace Charts
variable {D : Charts X G J} {x y z : X}

namespace Transit
variable {a b : I} {g : G}

theorem reparam {c d : I → X} (h : D.Transit c a b g)
    (f : I → I) (cont : Continuous f) (mon : Monotone f) (eq : ∀ t, d (f t) = c t) :
    D.Transit d (f a) (f b) g := by
  induction h with
  | @piece i a b le inside =>
    rw [← eq,← eq]
    apply piece i (mon le)
    intro t ht
    obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc le cont.continuousOn ht
    rw [eq]
    exact inside u hu
  | join _ _ hl hr => exact hl.join hr

theorem variation {Y : Type*} [TopologicalSpace Y] {u : Y} (c : Y → I → X)
    (hc : Continuous (Function.uncurry c))
    (h : D.Transit (c u) a b g) {i j : J}
    (hi : c u a ∈ D.U i) (hj : c u b ∈ D.U j) :
    ∀ᶠ v in 𝓝 u, D.Transit (c v) a b
      (D.val i (c v a) (c u a) * g * D.val j (c u b) (c v b)) := by
  have cont (t : I) : Continuous (fun v => c v t) :=
    hc.comp (continuous_id.prodMk continuous_const)
  induction h generalizing i j with
  | @piece k a b le inside =>
    have sub : {u} ×ˢ Icc a b ⊆ Function.uncurry c ⁻¹' D.U k := by
      rintro ⟨v,t⟩ ⟨hv,ht⟩
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact inside _ ht
    obtain ⟨U,V,hU,_,hu,hv,hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isClosed_Icc.isCompact ((D.op k).preimage hc) sub
    filter_upwards [hU.mem_nhds (hu (Set.mem_singleton u)),
      ((cont a).continuousAt (x := u)).eventually (D.trans i k _ hi (inside a (left_mem_Icc.mpr le))),
      ((cont b).continuousAt (x := u)).eventually (D.trans j k _ hj (inside b (right_mem_Icc.mpr le)))]
        with v h1 h2 h3
    rw [D.glue _ _ _ _ h2,D.glue _ _ _ _ (Eq.symm h3)]
    have eq : D.val k (c v a) (c u a) * D.val k (c u a) (c u b) *
        D.val k (c u b) (c v b) = D.val k (c v a) (c v b) := by simp [val,mul_assoc]
    rw [eq]
    exact piece k le fun t ht => hUV (show (v,t) ∈ U ×ˢ V from ⟨h1,hv ht⟩)
  | @join a m b g h _ _ il ir =>
    obtain ⟨k,hk⟩ := D.cov (c u m)
    filter_upwards [il hi hk,ir hk hj] with v l r
    have eq : D.val i (c v a) (c u a) * g * D.val k (c u m) (c v m) *
        (D.val k (c v m) (c u m) * h * D.val j (c u b) (c v b)) =
        D.val i (c v a) (c u a) * (g*h) * D.val j (c u b) (c v b) := by
      simp only [val]
      group
    exact eq ▸ l.join r
end Transit

variable (D : Charts X G J)

def T (p : Path x y) : G := Classical.choose (Transit.exists_path D p p.continuous)

theorem reads (p : Path x y) : Transit D p 0 1 (D.T p) :=
  Classical.choose_spec (Transit.exists_path D p p.continuous)

theorem in_chart (p : Path x y) (i : J) (sub : ∀ t, p t ∈ D.U i) :
    D.T p = D.val i x y := by
  simpa using (D.reads p).chart p.continuous (i := i) (fun t _ => sub t)

theorem read_refl (x : X) : D.T (Path.refl x) = 1 := by
  obtain ⟨i,hi⟩ := D.cov x
  rw [D.in_chart _ i (fun _ => hi),val,inv_mul_cancel]

theorem hom {p q : Path x y} (h : p.Homotopy q) : D.T p = D.T q := by
  let c := fun u t => h.eval u t
  have hc : Continuous (Function.uncurry c) := h.continuous
  obtain ⟨i,hi⟩ := D.cov x
  obtain ⟨j,hj⟩ := D.cov y
  have e : IsLocallyConstant (fun u => D.T (h.eval u)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    have e := Transit.variation c hc (u := u) (D.reads (h.eval u))
      (i := i) (j := j) (by simpa [c]) (by simpa [c])
    filter_upwards [e] with v hv
    exact Transit.unique (h.eval v).continuous (D.reads _) (by simpa [c,val] using! hv)
  simpa using e.apply_eq_of_preconnectedSpace 0 1

end Charts
end LeanK6.PeriodMaps.Atlas
