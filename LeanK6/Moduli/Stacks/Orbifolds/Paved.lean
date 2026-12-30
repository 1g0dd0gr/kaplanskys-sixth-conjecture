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

public import LeanK6.Moduli.Stacks.Orbifolds.Universal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Topology Filter Set FundamentalGroupoid
open scoped unitInterval

namespace Universal

variable {X : Type u} [TopologicalSpace X] (R : Regions X) (b : X)

def Continues (f : ∀ x : X, Route b x) : Prop :=
  ∀ i : X, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ R.U i) → f x ≫ arc p = f y

theorem interval (f : ∀ x : X, Route b x) (hf : Continues R b f) (c : C(I,X)) :
    f (c 0) ≫ arc (Path.id.map c.continuous) = f (c 1) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let tail (s : I) := PathConnectedSpace.somePath s 1
  let M (s : I) : Route b (c 1) := f (c s) ≫ arc ((tail s).map c.continuous)
  have near : IsLocallyConstant M := by
    refine (IsLocallyConstant.iff_eventually_eq M).mpr (fun s => ?_)
    have e := c.continuous.continuousAt.preimage_mem_nhds
      ((R.opens (c s)).mem_nhds (R.mem (c s)))
    filter_upwards [pathComponentIn_mem_nhds e] with t ht
    obtain ⟨p,hp⟩ := (show JoinedIn (c ⁻¹' R.U (c s)) s t from ht)
    have h := hf (c s) (p.map c.continuous) hp
    have k : arc (p.map c.continuous) ≫ arc ((tail t).map c.continuous) =
        arc ((tail s).map c.continuous) := by
      rw [← arc_trans,← Path.map_trans]
      exact _root_.Quotient.sound
        ((SimplyConnectedSpace.paths_homotopic (p.trans (tail t)) (tail s)).map c)
    change f (c t) ≫ arc ((tail t).map c.continuous) = f (c s) ≫ arc ((tail s).map c.continuous)
    rw [← h,Category.assoc,k]
  have h₀ : arc ((tail 0).map c.continuous) = arc (Path.id.map c.continuous) :=
    _root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c)
  have h₁ : arc ((tail 1).map c.continuous) = 𝟙 (FundamentalGroupoid.mk (c 1)) :=
    _root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic (tail 1) (Path.refl 1)).map c)
  have h := near.apply_eq_of_preconnectedSpace 0 1
  unfold M at h
  rwa [h₀,h₁,Category.comp_id] at h

theorem propagate (f : ∀ x : X, Route b x) (hf : Continues R b f) {x y : X} (p : Path x y) :
    f x ≫ arc p = f y := by
  have endpoints (z w : X) (e : p 0 = z) (e' : p 1 = w) :
      f z ≫ arc ((Path.id.map p.continuous).cast e.symm e'.symm) = f w := by
    subst z w
    exact interval R b f hf p.toContinuousMap
  exact endpoints x y p.source p.target

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {S : Type v} [TopologicalSpace S] {N : Type w} [Group N] [MulAction N S]
  [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] {P : S → X}

theorem section_of_paving (h : Spheres.Paving P N) :
    ∃ f : ∀ x : X, Route b x, Continues R b f := by
  let Z := R.cover b
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → X) :=
    FiberBundle.isCoveringMap
  obtain ⟨F,cF,eF,-⟩ := h.exists_lift cov continuous_id b
    (⟨b,(𝟙 (FundamentalGroupoid.mk b) : Route b b)⟩ : Z.TotalSpace) rfl
  let v (x : X) : Route b b := (F x).snd
  let f (x : X) : Route b x := v x ≫ R.reference b x x
  let sheet (i x : X) : Route b b := (Z.localTriv i (F x)).2
  have coordinate (i x : X) : sheet i x = v x ≫ R.turn b x i x := by
    unfold sheet
    rw [Z.localTriv_apply]
    change v x ≫ R.turn b (F x).proj i (F x).proj = _
    rw [show (F x).proj = x from eF x]
  have eq (i x : X) : f x = sheet i x ≫ R.reference b i x := by
    rw [coordinate,Regions.turn]
    simp only [f,Category.assoc,Groupoid.inv_eq_inv,IsIso.inv_hom_id,Category.comp_id]
  refine ⟨f,fun i x y p hp => ?_⟩
  have s : sheet i x = sheet i y :=
    Spheres.same_sheet (Z.localTriv i) cF (O := R.U i)
      (fun z hz => by
        change (F z).proj ∈ R.U i
        rw [show (F z).proj = z from eF z]
        exact hz) (show JoinedIn (R.U i) x y from ⟨p,hp⟩)
  rw [eq i x,eq i y,Category.assoc,R.extend b p hp,s]

theorem simply_connected (h : Spheres.Paving P N) (R : Regions X) : SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance,fun x y => ⟨fun p q => ?_⟩⟩
  obtain ⟨f,hf⟩ := section_of_paving R x h
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact (cancel_epi (f x)).mp ((propagate R x f hf p).trans (propagate R x f hf q).symm)

end Universal

end LeanK6.Divisibility.Orbifold
end
