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

public import LeanK6.Moduli.Stacks.GeneralForms.Integrals

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Orbifold.Atlas}

open scoped unitInterval
variable {ι : Type*} (C : ι → Neighborhood A) (E : LocalSystem A.Orb) (b : E.Z)

def LocalPieces : Prop := ∀ x : A.Obj, ∃ O ∈ 𝓝 x,
  ∀ (y z : A.Obj) (p : Path y z), (∀ t, p t ∈ O) → Computed C E b (A.segment ⟦p⟧)

theorem local_pieces (cover : ∀ x : A.Obj, ∃ i, x ∈ (C i).O)
    (gen : ∀ i, ∀ x ∈ (C i).U, ∀ y ∈ (C i).U, Computed C E b ((C i).plot.edge x y)) :
    LocalPieces C E b := by
  intro x
  obtain ⟨i,hi⟩ := cover x
  refine ⟨(C i).O,(C i).opened.mem_nhds hi,fun y z p hp => ?_⟩
  have hy : y ∈ (C i).O := p.source ▸ hp 0
  have hz : z ∈ (C i).O := p.target ▸ hp 1
  have eq := (C i).square p hp hy hz
  let v := (C i).arrow z hz
  have w := Computed.comp (Computed.comp (Computed.jump ((C i).arrow y hy))
    (gen i _ ((C i).inside hy) _ ((C i).inside hz))) (Computed.jump (Groupoid.inv v))
  rw [← eq,Category.assoc,← A.jump_comp,Groupoid.comp_inv,A.jump_id,Category.comp_id] at w
  exact w

theorem pieces_interval (h : LocalPieces C E b) (c : C(I,A.Obj)) :
    Computed C E b (A.segment ⟦Path.id.map c.continuous⟧) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let q (s : I) := PathConnectedSpace.somePath 0 s
  let f (s : I) := Computed C E b (A.segment ⟦(q s).map c.continuous⟧)
  have step {s t : I} (p : Path s t) (hp : Computed C E b (A.segment ⟦p.map c.continuous⟧)) :
      f s → f t := by
    intro hs
    have eq : A.segment ⟦(q s).map c.continuous⟧ ≫ A.segment ⟦p.map c.continuous⟧ =
        A.segment ⟦(q t).map c.continuous⟧ := by
      rw [← A.segment_trans]
      apply congrArg A.segment
      have k := (SimplyConnectedSpace.paths_homotopic ((q s).trans p) (q t)).map c
      rw [Path.map_trans] at k
      exact _root_.Quotient.sound k
    unfold f
    rw [← eq]
    exact Computed.comp hs hp
  have near : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr (fun s => ?_)
    obtain ⟨O,ho,gen⟩ := h (c s)
    have e := c.continuous.continuousAt.preimage_mem_nhds ho
    filter_upwards [pathComponentIn_mem_nhds e] with t ht
    obtain ⟨p,hp⟩ := (show JoinedIn (c ⁻¹' O) s t from ht)
    exact propext ⟨step p.symm (gen _ _ _ (fun u => hp (unitInterval.symm u))),
      step p (gen _ _ _ hp)⟩
  have h₀ : A.segment ⟦(q 0).map c.continuous⟧ = A.jump (𝟙 (c 0)) :=
    (congrArg A.segment (_root_.Quotient.sound
      ((SimplyConnectedSpace.paths_homotopic (q 0) (Path.refl 0)).map c))).trans
      ((A.segment_refl _).trans (A.jump_id _).symm)
  have h₁ : A.segment ⟦(q 1).map c.continuous⟧ = A.segment ⟦Path.id.map c.continuous⟧ :=
    congrArg A.segment (_root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c))
  have k := near.apply_eq_of_preconnectedSpace 1 0
  unfold f at k
  rw [h₀,h₁] at k
  rw [k]
  exact Computed.jump _

theorem computed_of_local (h : LocalPieces C E b) : ∀ ⦃x y : A.Orb⦄ (p : x ⟶ y), Computed C E b p := by
  intro x y q
  refine A.induction (fun {_ _} p => Computed C E b p) ?_ (fun g => .jump g)
    (fun _ _ hp hq => .comp hp hq) q
  intro u v g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have endpoints (z w : A.Obj) (e : p 0 = z) (e' : p 1 = w) :
      Computed C E b (A.segment ⟦(Path.id.map p.continuous).cast e.symm e'.symm⟧) := by
    subst z w
    exact pieces_interval C E b h p.toContinuousMap
  exact endpoints u v p.source p.target


theorem periods (cover : ∀ x, ∃ i, x ∈ (C i).O) (hb : Closed C b) {x y : A.Orb} (p : x ⟶ y)
    (t : E.fiber x) : Integral C E b p t ↔ t = b.val _ _ p := by
  refine ⟨fun h => h.value _ _ _ hb,fun e => ?_⟩
  obtain ⟨s,hs⟩ := computed_of_local C E b (local_pieces C E b cover (compute_edge C E b)) p
  rwa [e,← hs.value C E b hb]

theorem unique_period (cover : ∀ x, ∃ i, x ∈ (C i).O) (hb : Closed C b)
    {x y : A.Orb} (p : x ⟶ y) : ∃! t, Integral C E b p t :=
  ⟨b.val _ _ p,(periods C E b cover hb p _).mpr rfl,
    fun t h => (periods C E b cover hb p t).mp h⟩


end LeanK6.Divisibility.GeneralForms
end
