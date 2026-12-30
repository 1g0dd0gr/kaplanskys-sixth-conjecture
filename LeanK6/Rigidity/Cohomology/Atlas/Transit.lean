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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Group

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Transport for an arbitrary discrete structure group by finite subdivision. The overlap
ratios of the gauges are assumed locally constant.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]


structure Charts (X G J : Type*) [TopologicalSpace X] [Group G] where
  U : J → Set X
  op : ∀ i, IsOpen (U i)
  cov : ∀ x, ∃ i, x ∈ U i
  g : J → X → G
  trans : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, g i y * (g j y)⁻¹ = g i x * (g j x)⁻¹

namespace Charts

variable (D : Charts X G J)

def val (i : J) (x y : X) : G := (D.g i x)⁻¹ * D.g i y

theorem glue (i j : J) (x y : X) (h :
    D.g i x * (D.g j x)⁻¹ = D.g i y * (D.g j y)⁻¹) :
    D.val i x y = D.val j x y := by
  rw [val,val,inv_mul_eq_iff_eq_mul,← mul_assoc, h]
  group

theorem interval {p : I → X} (hp : Continuous p) {a b : I} (hle : a ≤ b)
    {i j : J} (hi : ∀ t ∈ Icc a b, p t ∈ D.U i)
    (hj : ∀ t ∈ Icc a b, p t ∈ D.U j) :
    D.val i (p a) (p b) = D.val j (p a) (p b) := by
  let f (t : I) := D.g i (p t) * (D.g j (p t))⁻¹
  apply D.glue
  refine (isPreconnected_Icc (a := a) (b := b)).induction₂ (fun x y => f x = f y)
    ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  intro x hx
  have e := (hp.continuousAt (x := x)).eventually (D.trans i j _ (hi x hx) (hj x hx))
  exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds e) fun _ h => Eq.symm h

inductive Transit (p : I → X) : I → I → G → Prop
  | piece (i : J) {a b : I} (le : a ≤ b) (inside : ∀ t ∈ Icc a b, p t ∈ D.U i) :
      Transit p a b (D.val i (p a) (p b))
  | join {a b c : I} {g h : G} :
      Transit p a b g → Transit p b c h → Transit p a c (g*h)

variable {D} {p : I → X} {a b c : I} {g h : G}

namespace Transit

theorem le (t : D.Transit p a b g) : a ≤ b := by
  induction t with
  | piece _ he _ => exact he
  | join _ _ i j => exact i.trans j

theorem refl (D : Charts X G J) (p : I → X) (a : I) : D.Transit p a a 1 := by
  obtain ⟨i,hi⟩ := D.cov (p a)
  simpa [val] using (piece (D := D) (p := p) i (le_refl a) (by simpa using hi))

theorem cut (t : D.Transit p a b g) (hc : c ∈ Icc a b) :
    ∃ u v, D.Transit p a c u ∧ D.Transit p c b v ∧ g = u*v := by
  induction t with
  | @piece i a b h inside =>
    exact ⟨_,_,piece i hc.1 (fun x hx => inside x ⟨hx.1,hx.2.trans hc.2⟩),
      piece i hc.2 (fun x hx => inside x ⟨hc.1.trans hx.1,hx.2⟩),
      by simp [val,mul_assoc]⟩
  | @join a m b g h l r il ir =>
    rcases le_total c m with e|e
    · obtain ⟨u,v,hu,hv,he⟩ := il ⟨hc.1,e⟩
      exact ⟨u,v*h,hu,hv.join r,by rw [he,mul_assoc]⟩
    · obtain ⟨u,v,hu,hv,he⟩ := ir ⟨e,hc.2⟩
      exact ⟨g*u,v,l.join hu,hv,by rw [he,mul_assoc]⟩

theorem chart (t : D.Transit p a b g) (hp : Continuous p) {i : J}
    (inside : ∀ x ∈ Icc a b, p x ∈ D.U i) :
    g = D.val i (p a) (p b) := by
  induction t with
  | piece j h w => exact D.interval hp h w inside
  | join l r il ir =>
    rw [il (fun x hx => inside x ⟨hx.1,hx.2.trans r.le⟩),
      ir (fun x hx => inside x ⟨l.le.trans hx.1,hx.2⟩)]
    simp [val,mul_assoc]

theorem unique (hp : Continuous p) (t : D.Transit p a b g)
    (u : D.Transit p a b h) : g = h := by
  induction t generalizing h with
  | piece _ _ inside => exact (u.chart hp inside).symm
  | join l r il ir =>
    obtain ⟨x,y,hx,hy,eq⟩ := u.cut ⟨l.le,r.le⟩
    rw [il hx,ir hy,eq]

theorem exists_path (D : Charts X G J) (p : I → X) (hp : Continuous p) :
    ∃ g, D.Transit p 0 1 g := by
  obtain ⟨t,t0,mon,⟨m,tm⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (D.op i).preimage hp)
      (fun x _ => mem_iUnion.mpr (D.cov (p x)))
  have step (n : ℕ) : ∃ g, D.Transit p 0 (t n) g := by
    induction n with
    | zero => rw [t0]; exact ⟨_,refl _ _ _⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨i,hi⟩ := sub n
      exact ⟨_,hg.join (piece i (mon n.le_succ) (fun _ hx => hi hx))⟩
  simpa [tm m le_rfl] using step m

end Transit
end Charts
end LeanK6.PeriodMaps.Atlas
