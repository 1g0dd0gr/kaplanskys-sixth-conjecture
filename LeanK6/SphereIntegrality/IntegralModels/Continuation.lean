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

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

theorem interval_glue {a b : ℝ} (ab : a ≤ b) (P : ℝ → ℝ → Prop)
    (prod : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z)
    (near : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, P (min s t) (max s t)) :
    P a b := by
  let S := {x | x ∈ Icc a b ∧ P a x}
  have start : a ∈ S := by
    have h := (near a (left_mem_Icc.mpr ab)).self_of_nhdsWithin (left_mem_Icc.mpr ab)
    exact ⟨left_mem_Icc.mpr ab,by simpa using h⟩
  have bd : BddAbove S := ⟨b,fun _ h => h.1.2⟩
  let t := sSup S
  have clo : t ∈ closure S := csSup_mem_closure ⟨a,start⟩ bd
  have sub : S ⊆ Icc a b := fun _ h => h.1
  have ht : t ∈ Icc a b := (closure_minimal sub isClosed_Icc) clo
  have reg := eventually_nhdsWithin_iff.mp (near t ht)
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_nhds.mp clo _ reg
  have st : s ≤ t := le_csSup bd hs'
  have at_t : P a t := prod a s t le_rfl hs'.1.1 st ht.2 hs'.2 (by
    simpa only [min_eq_left st,max_eq_right st] using hs hs'.1)
  by_cases e : t = b
  · rwa [e] at at_t
  have lt := lt_of_le_of_ne ht.2 e
  have w : ∀ᶠ x in 𝓝[>] t, x < b ∧ x ∈ Icc a b → P (min x t) (max x t) := by
    filter_upwards [reg.filter_mono nhdsWithin_le_nhds] with x h using fun H => h H.2
  have htx : ∀ᶠ x in 𝓝[>] t, t < x := self_mem_nhdsWithin
  have hxb : ∀ᶠ x in 𝓝[>] t, x < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)
  obtain ⟨x,tx,xb,hx⟩ := (htx.and (hxb.and w)).exists
  have tx' : t < x := tx
  have ax := ht.1.trans tx'.le
  have xb' : x < b := xb
  have xt := hx ⟨xb',ax,xb'.le⟩
  rw [min_eq_right tx'.le,max_eq_left tx'.le] at xt
  have mem : x ∈ S := ⟨⟨ax,xb'.le⟩,prod a t x le_rfl ht.1 tx'.le xb'.le at_t xt⟩
  exact (tx'.not_ge (le_csSup bd mem)).elim

theorem interval_propagate {a b : ℝ} (P : ℝ → Prop)
    (loc : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝[Icc a b] x, P x ↔ P y)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (p : P x) : P y := by
  have h : IsLocallyConstant fun z : Icc a b => P z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have t : Tendsto (fun v : Icc a b => v.val) (𝓝 z) (𝓝[Icc a b] z.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.tendsto z,Eventually.of_forall (fun v => v.property)⟩
    filter_upwards [t.eventually (loc z z.property)] with w e using propext e.symm
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact (h.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩).mp p

structure Estimate (X M : Type*) [Group M] where
  bd : X → X → ℝ → M → Prop
  gap : X → X → ℝ → M → M → Prop
  id : ∀ x, bd x x 0 1
  mono : ∀ {x y a b U}, bd x y a U → a ≤ b → bd x y b U
  mul : ∀ {x y z a b U V}, bd x y a U → bd y z b V → bd x z (a+b) (U*V)
  inv : ∀ {x y a U}, bd x y a U → bd y x a U⁻¹
  refl : ∀ {x y a U}, gap x y a U U
  symm : ∀ {x y a U V}, gap x y a U V → gap x y a V U
  trans : ∀ {x y a U V W}, gap x y a U V → gap x y a V W → gap x y a U W
  relax : ∀ {x y a b U V}, gap x y a U V → a ≤ b → gap x y b U V
  left : ∀ {x y z a b U V W}, bd x y a U → gap y z b V W → gap x z (a+b) (U*V) (U*W)
  right : ∀ {x y z a b U V W}, gap x y a U V → bd y z b W → gap x z (a+b) (U*W) (V*W)

structure Germ (E : Estimate X M) (k : ℝ) where
  F : X → X → M
  self : ∀ x, F x x = 1
  small : ∀ x, ∀ᶠ y in 𝓝 x, E.bd x y 1 (F x y)
  law : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, E.gap x z k (F x y * F y z) (F x z)

namespace Estimate
variable {E : Estimate X M}

omit [TopologicalSpace X] in
theorem locally {x y : X} {a b c : ℝ} {u : ℝ → M}
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, E.gap x y c (u t) (u s))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : E.gap x y c (u s) (u t) := by
  refine interval_propagate (fun z => E.gap x y c (u s) (u z)) ?_ hs ht E.refl
  intro v hv
  filter_upwards [h v hv] with w e using ⟨fun l => E.trans l e,fun l => E.trans l (E.symm e)⟩

end Estimate
end SphereIntegrality
end
