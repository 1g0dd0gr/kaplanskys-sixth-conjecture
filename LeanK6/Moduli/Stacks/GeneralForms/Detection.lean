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

public import LeanK6.Moduli.Stacks.GeneralForms.Analytic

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

variable (E : LocalSystem A.Orb) (b : E.Z)

def LocallyZero : Prop := ∀ x : A.Obj, ∃ O ∈ 𝓝 x,
  ∀ y : A.Obj, ∀ p : Path x y, (∀ t, p t ∈ O) → b.val _ _ (A.segment ⟦p⟧) = 0

theorem interval_zero (h : LocallyZero E b) (c : C(I,A.Obj)) :
    b.val _ _ (A.segment ⟦Path.id.map c.continuous⟧) = 0 := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let q (s : I) := PathConnectedSpace.somePath 0 s
  let f (s : I) := b.val _ _ (A.segment ⟦(q s).map c.continuous⟧)
  have near : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr (fun s => ?_)
    obtain ⟨O,ho,local_zero⟩ := h (c s)
    have e := c.continuous.continuousAt.preimage_mem_nhds ho
    filter_upwards [pathComponentIn_mem_nhds e] with t ht
    obtain ⟨p,hp⟩ := (show JoinedIn (c ⁻¹' O) s t from ht)
    have eq : A.segment ⟦(q s).map c.continuous⟧ ≫ A.segment ⟦p.map c.continuous⟧ =
        A.segment ⟦(q t).map c.continuous⟧ := by
      rw [← A.segment_trans]
      apply congrArg A.segment
      have k := (SimplyConnectedSpace.paths_homotopic ((q s).trans p) (q t)).map c
      rw [Path.map_trans] at k
      exact _root_.Quotient.sound k
    change f t = f s
    unfold f
    rw [← eq,b.property,local_zero _ _ hp,map_zero (E.T _),add_zero]
  have h₀ : A.segment ⟦(q 0).map c.continuous⟧ = 𝟙 (A.vertex (c 0)) :=
    (congrArg A.segment (_root_.Quotient.sound
      ((SimplyConnectedSpace.paths_homotopic (q 0) (Path.refl 0)).map c))).trans (A.segment_refl _)
  have h₁ : A.segment ⟦(q 1).map c.continuous⟧ = A.segment ⟦Path.id.map c.continuous⟧ :=
    congrArg A.segment (_root_.Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map c))
  have k := near.apply_eq_of_preconnectedSpace 1 0
  unfold f at k
  rwa [h₀,h₁,E.cocycle_id] at k

theorem path_zero (h : LocallyZero E b) {x y : A.Obj} (p : Path x y) :
    b.val _ _ (A.segment ⟦p⟧) = 0 := by
  have endpoints (z w : A.Obj) (e : p 0 = z) (e' : p 1 = w) :
      b.val _ _ (A.segment ⟦(Path.id.map p.continuous).cast e.symm e'.symm⟧) = 0 := by
    subst z w
    exact interval_zero E b h p.toContinuousMap
  exact endpoints x y p.source p.target

theorem local_to_global (h : LocallyZero E b) (n : Normalized E b) : b = 0 := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun r => ?_)
  refine A.induction (fun {_ _} q => b.val _ _ q = 0) ?_ (@n) ?_ r
  · intro u v q
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact path_zero E b h p
  · intro u v w q s hq hs
    rw [b.property,hq,hs,map_zero,zero_add]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : Plot A.Orb V)

theorem potential_zero_on {S : Set V} (o : IsOpen S) (k : Convex ℝ S)
    (h : ∀ x ∈ S, p.RegularAt E b x) (hz : ∀ x ∈ S, ∀ v, p.form E b x v = 0)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : p.potential E b x y = 0 := by
  let f := fun t => coords _ (p.potential E b x t)
  have d : DifferentiableOn ℝ f S := fun z hz =>
    DifferentiableAt.differentiableWithinAt (p.recenter E b x z (h z hz)).1
  have c : ∀ z ∈ S, fderivWithin ℝ f S z = 0 := by
    intro z hs
    rw [fderivWithin_of_isOpen o hs]
    apply ContinuousLinearMap.ext
    intro v
    unfold f
    rw [← coordinates,(p.recenter E b x z (h z hs)).2,hz z hs,map_zero,map_zero]
    rfl
  exact ((coords (E.fiber (p.pt x))).injective (k.is_const_of_fderivWithin_eq_zero (f:=f) d c hy hx)).trans (p.based E b x)


end LeanK6.Divisibility.GeneralForms
end
