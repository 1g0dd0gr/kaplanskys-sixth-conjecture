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

public import LeanK6.Rigidity.Pentagon.Ratio

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

def represented (r : ℕ) [NeZero r] (x : Config m) : ↥(chamber m r) :=
  ⟨(realRoots r x).toStable,(realRoots_positive x).chamber⟩

theorem represented_continuous : Continuous (represented (m:=m) r) :=
  (Roots.toStable_continuous.comp realRoots_continuous).subtype_mk _

theorem coordinates (x : Config m) (p : Triple m) :
    coords m r (represented r x) p = coord r (fraction x p) :=
  general_ratio x _ _ _ p.property.1 p.property.2

theorem at_ratio (q : ↥(chamber m r)) (p : Triple m) :
    ∃ t : I, coords m r q p = coord r t := by
  let f : Fin 3 → Fin m := ![p.val.1,p.val.2.1,p.val.2.2]
  have hf : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact p.property.1
    · exact p.property.2
  obtain ⟨t,ht⟩ := restrict_arc f hf q.property
  exact ⟨t,(congrArg (fun x => x 0 1 2) ht).trans (arc_value t)⟩

theorem coord_embed (r : ℕ) [NeZero r] : IsEmbedding (fun t : I => coord r t) :=
  ((coord_continuous.comp continuous_subtypeVal).isClosedEmbedding
    (fun x y e => Subtype.ext (coord_inj x.property.1 y.property.1 e))).isEmbedding

theorem ratios_countable (m r : ℕ) [NeZero r] : FirstCountableTopology ↥(chamber m r) := by
  have : CompactSpace ↥(chamber m r) := isCompact_iff_compactSpace.mp chamber_closed.isCompact
  choose t ht using fun q : ↥(chamber m r) => fun p => at_ratio q p
  have c : Continuous t := by
    apply continuous_pi
    intro p
    apply (coord_embed r).continuous_iff.mpr
    change Continuous (fun q => coord r (t q p))
    simp_rw [← ht]
    exact (continuous_apply p).comp (coords_embedding m r).isEmbedding.continuous
  have inj : Function.Injective t := by
    intro x y e
    apply (coords_embedding m r).isEmbedding.injective
    funext p
    rw [ht,ht,e]
  exact (c.isClosedEmbedding inj).isEmbedding.firstCountableTopology

theorem dense_represented (m r : ℕ) [NeZero r] : DenseRange (represented (m:=m) r) := by
  intro q
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,Set.mem_preimage]
  have hq : q.val ∈ chamber m r := q.property
  change q.val ∈ closure (Roots.toStable '' {u : Roots m r | Positive u}) at hq
  rw [positive_range] at hq
  rw [← Set.range_comp] at hq ⊢
  exact hq

theorem configuration_approx (q : ↥(chamber m r)) :
    ∃ f : ℤ → Config m, Tendsto (fun k => represented r (f k)) atTop (𝓝 q) := by
  let : FirstCountableTopology ↥(chamber m r) := ratios_countable m r
  obtain ⟨g,hg,h⟩ := mem_closure_iff_seq_limit.mp (dense_represented m r q)
  choose x hx using hg
  have ht : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (i:ℤ)] with j hj
    omega
  exact ⟨fun n => x n.toNat,(h.comp ht).congr' (Eventually.of_forall fun n => (hx n.toNat).symm)⟩

theorem linear_limit (q : ↥(chamber m r)) (f : ℤ → Config m)
    (h : Tendsto (fun k => represented r (f k)) atTop (𝓝 q)) :
    Tendsto (fun s => represented r (linear f s)) atTop (𝓝 q) := by
  have emb := coord_embed r
  apply (coords_embedding m r).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨t,ht⟩ := at_ratio q p
  have hs := tendsto_pi_nhds.mp ((coords_embedding m r).isEmbedding.tendsto_nhds_iff.mp h) p
  simp only [Function.comp_apply,coordinates,ht] at hs ⊢
  have ht' : Tendsto (fun n => (⟨fraction (f n) p,range_fraction (f n) p⟩ : I)) atTop (𝓝 t) :=
    emb.tendsto_nhds_iff.mpr hs
  have c := (continuous_subtypeVal.tendsto _).comp ht'
  have a := fraction_limit f (p:=p) (c:=t) c
  exact (coord_continuous.tendsto _).comp a

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
