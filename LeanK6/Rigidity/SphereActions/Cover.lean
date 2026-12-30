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

public import LeanK6.Rigidity.SphereActions.Sheets

@[expose] public section

set_option autoImplicit false

/-! §4.1. The covering space of labelled stable spheres, and the action of
the braids on it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

variable {m r : ℕ} [NeZero r]

section Stalk

/-- The open spheres near a stable sphere. -/
def stalk (y : Stable m r) : Filter (Roots m r) := comap Roots.toStable (𝓝 y)

instance (y : Stable m r) : (stalk y).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨V,hV,o,hy⟩ := mem_nhds_iff.mp ht
  obtain ⟨u,hu⟩ := dense_open.exists_mem_open o ⟨y,hy⟩
  exact ⟨u,hV hu⟩

theorem stalk_mem {y : Stable m r} {V : Set (Stable m r)} (hV : V ∈ 𝓝 y) :
    ∀ᶠ u in stalk y, u.toStable ∈ V := preimage_mem_comap hV

/-- A property of the open spheres near y holds near all y' near y. -/
theorem stalk_near {y : Stable m r} {p : Roots m r → Prop} (h : ∀ᶠ u in stalk y, p u) :
    ∀ᶠ y' in 𝓝 y, ∀ᶠ u in stalk y', p u := by
  filter_upwards [eventually_nhds_iff.mpr (by
    simpa only [stalk,eventually_comap,eventually_nhds_iff] using h :
      ∃ t : Set (Stable m r), (∀ x ∈ t, ∀ u : Roots m r, u.toStable = x → p u) ∧ IsOpen t ∧ y ∈ t)
    |>.eventually_nhds] with y' h'
  exact eventually_comap.mpr h'

theorem stalk_self {u : Roots m r} {p : Roots m r → Prop} (h : ∀ᶠ v in stalk u.toStable, p v) :
    p u := (eventually_comap.mp h).self_of_nhds u rfl

theorem stalk_smul (g : Disk m) {y : Stable m r} {p : Roots m r → Prop}
    (h : ∀ᶠ u in stalk y, p u) : ∀ᶠ u in stalk (g • y), p (g⁻¹ • u) := by
  refine eventually_comap.mpr ?_
  have t : Tendsto (fun z : Stable m r => g⁻¹ • z) (𝓝 (g • y)) (𝓝 y) := by
    have := (continuous_const_smul (g⁻¹) : Continuous fun z : Stable m r => g⁻¹ • z).tendsto (g • y)
    rwa [inv_smul_smul] at this
  filter_upwards [t.eventually (eventually_comap.mp h)] with z hz u hu
  refine hz (g⁻¹ • u) ?_
  rw [Roots.smul_stable,hu]

end Stalk

namespace Patch

/-- Two labels near a stable sphere differ by a braid which acts trivially. -/
theorem ratio (p q : Patch m r) {y : Stable m r} (h₁ : y ∈ p.V) (h₂ : y ∈ q.V) :
    ∃ c : quiet m r, ∀ᶠ u in stalk y, p.f u = c * q.f u := by
  obtain ⟨s,hy,hs,hc⟩ := exists_patch y ((p.opens.inter q.opens).mem_nhds ⟨h₁,h₂⟩)
  obtain ⟨u₀,h₀⟩ := hc.nonempty
  refine ⟨⟨_,(p.marked u₀ (hs h₀).1).ratio (q.marked u₀ (hs h₀).2)⟩,?_⟩
  filter_upwards [stalk_mem (s.opens.mem_nhds hy)] with u hu
  have e := Step.FlatOn.ratio hc.isConnected.isPreconnected
    (fun v hv => p.flat v (hs hv).1) (fun v hv => q.flat v (hs hv).2) h₀ hu
  change p.f u = p.f u₀ * (q.f u₀)⁻¹ * q.f u
  rw [e,inv_mul_cancel_right]

/-- The braid by which the labels p differ from the labels q. -/
def turn (p q : Patch m r) (y : Stable m r) : quiet m r :=
  if h : ∃ c : quiet m r, ∀ᶠ u in stalk y, p.f u = c * q.f u then h.choose else 1

theorem turn_spec (p q : Patch m r) {y : Stable m r} (h₁ : y ∈ p.V) (h₂ : y ∈ q.V) :
    ∀ᶠ u in stalk y, p.f u = p.turn q y * q.f u := by
  have h := p.ratio q h₁ h₂
  rw [turn,dite_eq_left h]
  exact h.choose_spec

theorem turn_eq {p q : Patch m r} {y : Stable m r} {c : quiet m r}
    (h : ∀ᶠ u in stalk y, p.f u = c * q.f u) : p.turn q y = c := by
  have h' : ∃ c : quiet m r, ∀ᶠ u in stalk y, p.f u = c * q.f u := ⟨c,h⟩
  rw [turn,dite_eq_left h']
  obtain ⟨u,a,b⟩ := (h'.choose_spec.and h).exists
  rw [b] at a
  exact Subtype.ext (mul_right_cancel a).symm

/-- Labels which agree at arbitrarily close open spheres agree. -/
theorem agree {p q : Patch m r} {y : Stable m r} (h₁ : y ∈ p.V) (h₂ : y ∈ q.V)
    (h : ∃ᶠ u in stalk y, p.f u = q.f u) : ∀ᶠ u in stalk y, p.f u = q.f u := by
  obtain ⟨c,hc⟩ := p.ratio q h₁ h₂
  obtain ⟨u,a,b⟩ := (h.and_eventually hc).exists
  rw [a,right_eq_mul] at b
  filter_upwards [hc] with v hv
  rw [hv,b,one_mul]

end Patch

instance : TopologicalSpace (quiet m r) := ⊥
instance : DiscreteTopology (quiet m r) := ⟨rfl⟩

variable (m r) in
/-- The covering space of labels. -/
def sheets : FiberBundleCore (Patch m r) (Stable m r) (quiet m r) where
  baseSet p := p.V
  isOpen_baseSet p := p.opens
  indexAt y := (exists_patch y univ_mem).choose
  mem_baseSet_at y := (exists_patch y univ_mem).choose_spec.1
  coordChange p q y v := v * p.turn q y
  coordChange_self p y _ v := by
    rw [Patch.turn_eq (c := 1) (Eventually.of_forall fun u => (one_mul _).symm),mul_one]
  continuousOn_coordChange p q := by
    rintro ⟨y,v⟩ ⟨⟨h₁,h₂⟩,-⟩
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := v * p.turn q y)).congr
    have e₀ : ∀ᶠ y' in 𝓝 y, p.turn q y' = p.turn q y := by
      filter_upwards [stalk_near (p.turn_spec q h₁ h₂)] with y' h
      exact Patch.turn_eq h
    have e₁ : ∀ᶠ z : Stable m r × quiet m r in 𝓝 (y,v), p.turn q z.1 = p.turn q y :=
      (continuous_fst.tendsto (y,v)).eventually e₀
    have e₂ : ∀ᶠ z : Stable m r × quiet m r in 𝓝 (y,v), z.2 = v :=
      eventually_same (f := Prod.snd) continuous_snd.continuousAt
    filter_upwards [e₁,e₂] with z a b
    rw [a,b]
  coordChange_comp p q s y h v := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
    have e : p.turn s y = p.turn q y * q.turn s y := by
      apply Patch.turn_eq
      filter_upwards [p.turn_spec q h₁ h₂,q.turn_spec s h₂ h₃] with u a b
      rw [a,b,Subgroup.coe_mul,mul_assoc]
    rw [e,mul_assoc]

variable (m r) in
/-- The labelled stable spheres. -/
abbrev Labelled := Bundle.TotalSpace (quiet m r) (sheets m r).Fiber

namespace Labelled

theorem isCoveringMap : IsCoveringMap (Bundle.TotalSpace.proj : Labelled m r → Stable m r) :=
  FiberBundle.isCoveringMap

/-- The labels near a labelled stable sphere. -/
def patch (p : Labelled m r) : Patch m r :=
  ((sheets m r).indexAt p.proj).shift (show quiet m r from p.snd)

theorem mem_patch (p : Labelled m r) : p.proj ∈ p.patch.V := (sheets m r).mem_baseSet_at p.proj

/-- The point with given labels. -/
def point (y : Stable m r) (q : Patch m r) : Labelled m r :=
  ⟨y,q.turn ((sheets m r).indexAt y) y⟩

theorem patch_point {y : Stable m r} {q : Patch m r} (h : y ∈ q.V) :
    ∀ᶠ u in stalk y, (point y q).patch.f u = q.f u := by
  filter_upwards [q.turn_spec _ h ((sheets m r).mem_baseSet_at y)] with u hu
  exact hu.symm

theorem ext {p q : Labelled m r} (h : p.proj = q.proj)
    (e : ∃ᶠ u in stalk p.proj, p.patch.f u = q.patch.f u) : p = q := by
  obtain ⟨y,v⟩ := p
  obtain ⟨y',v'⟩ := q
  change y = y' at h
  subst h
  obtain ⟨u,hu⟩ := e.exists
  have e : v = v' := Subtype.ext (mul_right_cancel hu)
  rw [e]

theorem point_patch (p : Labelled m r) : point p.proj p.patch = p :=
  ext rfl (patch_point p.mem_patch).frequently

/-- Labels which agree near y define the same point. -/
theorem point_eq {y : Stable m r} {p q : Patch m r} (h₁ : y ∈ p.V) (h₂ : y ∈ q.V)
    (h : ∃ᶠ u in stalk y, p.f u = q.f u) : point y p = point y q := by
  refine ext rfl (Eventually.frequently ?_)
  filter_upwards [patch_point h₁,patch_point h₂,Patch.agree h₁ h₂ h] with u a b c
  exact a.trans (c.trans b.symm)

/-- A family of labelled spheres with one label is continuous. -/
theorem continuousAt_of {Z : Type*} [TopologicalSpace Z] {Φ : Z → Labelled m r} {z : Z}
    (h : ContinuousAt (fun z => (Φ z).proj) z) (q : Patch m r) (hq : (Φ z).proj ∈ q.V)
    (e : ∀ᶠ z' in 𝓝 z, ∀ᶠ u in stalk (Φ z').proj, (Φ z').patch.f u = q.f u) :
    ContinuousAt Φ z := by
  let T := (sheets m r).localTriv q
  have src : Φ z ∈ T.source := ((sheets m r).mem_localTriv_source q _).mpr hq
  have back : Φ ⁻¹' T.source ∈ 𝓝 z := by
    filter_upwards [h.eventually (q.opens.mem_nhds hq)] with z' hz
    exact ((sheets m r).mem_localTriv_source q _).mpr hz
  refine (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left back).mpr ?_
  refine (h.prodMk (continuousAt_const (y := (1 : quiet m r)))).congr ?_
  filter_upwards [e] with z' hz
  refine Prod.ext rfl ?_
  change (1 : quiet m r) = (show quiet m r from (Φ z').snd) *
    ((sheets m r).indexAt (Φ z').proj).turn q (Φ z').proj
  rw [eq_comm,mul_eq_one_iff_eq_inv']
  refine Patch.turn_eq ?_
  filter_upwards [hz] with u hu
  rw [← hu]
  exact (inv_mul_cancel_left _ _).symm

/-- The labels do not change near a labelled sphere. -/
theorem patch_near (p : Labelled m r) :
    ∀ᶠ p' in 𝓝 p, ∀ᶠ u in stalk p'.proj, p'.patch.f u = p.patch.f u := by
  let q := p.patch
  let T := (sheets m r).localTriv q
  have src : p ∈ T.source := ((sheets m r).mem_localTriv_source q _).mpr p.mem_patch
  have key {p' : Labelled m r} (h : p'.proj ∈ q.V) :
      ∀ᶠ u in stalk p'.proj, p'.patch.f u = (T p').2 * q.f u := by
    filter_upwards [((sheets m r).indexAt p'.proj).turn_spec q
      ((sheets m r).mem_baseSet_at p'.proj) h] with u hu
    change (show quiet m r from p'.snd) * ((sheets m r).indexAt p'.proj).f u =
      ((show quiet m r from p'.snd) * ((sheets m r).indexAt p'.proj).turn q p'.proj : quiet m r) * q.f u
    rw [hu,Subgroup.coe_mul,mul_assoc]
  have one : (T p).2 = 1 := by
    obtain ⟨u,hu⟩ := (key p.mem_patch).exists
    exact Subtype.ext (right_eq_mul.mp hu)
  have c : ContinuousAt (fun p' => (T p').2) p :=
    continuous_snd.continuousAt.comp (T.toOpenPartialHomeomorph.continuousAt src)
  filter_upwards [eventually_same c,(FiberBundle.continuous_proj _ _).continuousAt.eventually
    (q.opens.mem_nhds p.mem_patch)] with p' a b
  filter_upwards [key b] with u hu
  rw [hu,a,one,Subgroup.coe_one,one_mul]

end Labelled

end LeanK6.PeriodMaps.Spheres
end
