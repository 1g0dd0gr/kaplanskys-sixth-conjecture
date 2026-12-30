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

public import LeanK6.Moduli.Stacks.GeneralForms.Tests
public import LeanK6.Moduli.Stacks.GeneralForms.Neighborhood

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

variable {ι J : Type*} (P : ι → Test A.Orb) (C : J → Neighborhood A)

def LocallyGenerated : Prop := ∀ x : A.Obj, ∃ O ∈ 𝓝 x,
  ∀ (y z : A.Obj) (p : Path y z), (∀ t, p t ∈ O) → Generated P (A.segment ⟦p⟧)

theorem local_probes (cover : ∀ x : A.Obj, ∃ i, x ∈ (C i).O)
    (gen : ∀ i, ∀ x ∈ (C i).U, ∀ y ∈ (C i).U, Generated P ((C i).plot.edge x y)) :
    LocallyGenerated P := by
  intro x
  obtain ⟨i,hi⟩ := cover x
  refine ⟨(C i).O,(C i).opened.mem_nhds hi,fun y z p hp => ?_⟩
  have hy : y ∈ (C i).O := p.source ▸ hp 0
  have hz : z ∈ (C i).O := p.target ▸ hp 1
  have eq := (C i).square p hp hy hz
  let v := (C i).arrow z hz
  have w := Generated.comp (Generated.comp (Generated.jump ((C i).arrow y hy))
    (gen i _ ((C i).inside hy) _ ((C i).inside hz))) (Generated.jump (Groupoid.inv v))
  rw [← eq,Category.assoc,← A.jump_comp,Groupoid.comp_inv,A.jump_id,Category.comp_id] at w
  exact w

theorem generated_interval (h : LocallyGenerated P) (c : C(I,A.Obj)) :
    Generated P (A.segment ⟦Path.id.map c.continuous⟧) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let q (s : I) := PathConnectedSpace.somePath 0 s
  let f (s : I) := Generated P (A.segment ⟦(q s).map c.continuous⟧)
  have step {s t : I} (p : Path s t) (hp : Generated P (A.segment ⟦p.map c.continuous⟧)) :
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
    exact Generated.comp hs hp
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
  exact Generated.jump _

theorem spans_of_local (h : LocallyGenerated P) : Spans P := by
  intro x y q
  refine A.induction (fun {_ _} p => Generated P p) ?_ (fun g => .jump g)
    (fun _ _ hp hq => .comp hp hq) q
  intro u v g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have endpoints (z w : A.Obj) (e : p 0 = z) (e' : p 1 = w) :
      Generated P (A.segment ⟦(Path.id.map p.continuous).cast e.symm e'.symm⟧) := by
    subst z w
    exact generated_interval P h p.toContinuousMap
  exact endpoints u v p.source p.target


end LeanK6.Divisibility.GeneralForms
end
