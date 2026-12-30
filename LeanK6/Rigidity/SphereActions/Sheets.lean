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

public import LeanK6.Rigidity.SphereActions.Local

@[expose] public section

set_option autoImplicit false

/-! §4.1. The space of labelled stable spheres. A point is a stable sphere
together with a label, in the braids modulo the r-th powers of the twists,
of the open spheres near it. It is a covering of the space of stable
spheres, and the braids act on it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

/-- Functions which vary by the steps have a constant ratio on a connected set. -/
theorem Step.FlatOn.ratio {B G : Type*} [TopologicalSpace B] [Group G] {τ : Step B G}
    {f g : B → G} {s : Set B} (hs : IsPreconnected s) (hf : τ.FlatOn f s) (hg : τ.FlatOn g s)
    {u v : B} (hu : u ∈ s) (hv : v ∈ s) : f u * (g u)⁻¹ = f v * (g v)⁻¹ := by
  refine hs.induction₂ (fun u v => f u * (g u)⁻¹ = f v * (g v)⁻¹) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hu hv
  refine nhdsWithin_le_nhds ?_
  filter_upwards [hf x hx,hg x hx] with y h₁ h₂
  rw [h₁,h₂,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

variable {m r : ℕ} [NeZero r]

theorem bars_smul (b : Disk m) (u v : Roots m r) :
    (bars m r).val (b • u) (b • v) = (bars m r).val u v :=
  congrArg (QuotientGroup.mk' (relators m r)) (track_smul b u v)

section Marked

/-- The class x contains a label of the open sphere u. -/
def Marked (x : Bar m r) (u : Roots m r) : Prop :=
  ∃ b : Disk m, QuotientGroup.mk' (relators m r) b = x ∧ Principal (b⁻¹ • u)

variable (m r) in
/-- The braids which act trivially on the open spheres, modulo the relators. -/
def quiet : Subgroup (Bar m r) := (still m r).map (QuotientGroup.mk' (relators m r))

instance : (quiet m r).Normal :=
  Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

theorem exists_marked (u : Roots m r) : ∃ x, Marked x u := by
  obtain ⟨b,hb⟩ := exists_label u
  exact ⟨_,b,rfl,hb⟩

theorem Marked.step {x : Bar m r} {u : Roots m r} (h : Marked x u) :
    ∀ᶠ v in 𝓝 u, Marked (x * (bars m r).val u v) v := by
  obtain ⟨b,rfl,hb⟩ := h
  filter_upwards [hb.step] with v hv
  exact ⟨_,map_mul _ _ _,hv⟩

theorem Marked.ratio {x y : Bar m r} {u : Roots m r} (hx : Marked x u) (hy : Marked y u) :
    x * y⁻¹ ∈ quiet m r := by
  obtain ⟨b,rfl,hb⟩ := hx
  obtain ⟨c,rfl,hc⟩ := hy
  refine ⟨b * c⁻¹,?_,by rw [map_mul,map_inv]⟩
  have h := hb.ratio hc
  exact (Subgroup.Normal.mem_comm_iff inferInstance).mp h

theorem Marked.change {x c : Bar m r} {u : Roots m r} (hx : Marked x u) (hc : c ∈ quiet m r) :
    Marked (c * x) u := by
  obtain ⟨b,rfl,hb⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hc
  refine ⟨d * b,map_mul _ _ _,?_⟩
  have h : d⁻¹ ∈ still m r := inv_mem hd
  rw [mul_inv_rev,mul_smul,mem_still.mp h]
  exact hb

theorem Marked.smul {x : Bar m r} {u : Roots m r} (g : Disk m) (h : Marked x (g⁻¹ • u)) :
    Marked (QuotientGroup.mk' (relators m r) g * x) u := by
  obtain ⟨b,rfl,hb⟩ := h
  refine ⟨g * b,map_mul _ _ _,?_⟩
  rw [mul_inv_rev,mul_smul]
  exact hb

/-- A function which varies by the steps and labels one sphere labels all. -/
theorem Marked.spread {f : Roots m r → Bar m r} {s : Set (Roots m r)} (hs : IsPreconnected s)
    (hf : (bars m r).FlatOn f s) {u v : Roots m r} (hu : u ∈ s) (hv : v ∈ s)
    (h : Marked (f u) u) : Marked (f v) v := by
  refine (hs.induction₂ (fun u v => Marked (f u) u ↔ Marked (f v) v) (fun x hx => ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hu hv).mp h
  refine nhdsWithin_le_nhds ?_
  obtain ⟨y,hy⟩ := exists_marked x
  filter_upwards [hf x hx,hy.step] with v h₁ h₂
  rw [h₁]
  constructor
  · intro k
    have e : f x * (bars m r).val x v = (f x * y⁻¹) * (y * (bars m r).val x v) := by group
    rw [e]
    exact h₂.change (k.ratio hy)
  · intro k
    have q := k.ratio h₂
    have e : f x * (bars m r).val x v * (y * (bars m r).val x v)⁻¹ = f x * y⁻¹ := by group
    rw [e] at q
    have := hy.change q
    rwa [inv_mul_cancel_right] at this

end Marked

variable (m r) in
/-- Labels of the open spheres over an open set of stable spheres. -/
structure Patch where
  V : Set (Stable m r)
  f : Roots m r → Bar m r
  opens : IsOpen V
  flat : (bars m r).FlatOn f (Roots.toStable ⁻¹' V)
  marked : ∀ u, u.toStable ∈ V → Marked (f u) u

namespace Patch

/-- The labels are multiplied by a braid which acts trivially. -/
def shift (q : Patch m r) (c : quiet m r) : Patch m r where
  V := q.V
  f u := c * q.f u
  opens := q.opens
  flat u hu := by
    filter_upwards [q.flat u hu] with v hv
    rw [hv,mul_assoc]
  marked u hu := (q.marked u hu).change c.property

/-- The labels after a braid. -/
def smul (g : Disk m) (q : Patch m r) : Patch m r where
  V := {y | g⁻¹ • y ∈ q.V}
  f u := QuotientGroup.mk' (relators m r) g * q.f (g⁻¹ • u)
  opens := q.opens.preimage (continuous_const_smul _)
  flat u hu := by
    have h : (g⁻¹ • u).toStable ∈ q.V := by rw [Roots.smul_stable]; exact hu
    filter_upwards [((continuous_const_smul g⁻¹).tendsto u).eventually (q.flat _ h)] with v hv
    rw [hv,bars_smul,mul_assoc]
  marked u hu := Marked.smul g (q.marked _ (by rw [Roots.smul_stable]; exact hu))

def restrict (q : Patch m r) {W : Set (Stable m r)} (hW : IsOpen W) : Patch m r where
  V := q.V ∩ W
  f := q.f
  opens := q.opens.inter hW
  flat u hu := q.flat u hu.1
  marked u hu := q.marked u hu.1

theorem smul_connected (g : Disk m) (q : Patch m r)
    (h : IsPathConnected (Roots.toStable ⁻¹' q.V : Set (Roots m r))) :
    IsPathConnected (Roots.toStable ⁻¹' (q.smul g).V : Set (Roots m r)) := by
  have e : (Roots.toStable ⁻¹' (q.smul g).V : Set (Roots m r)) =
      (fun u => g • u) '' (Roots.toStable ⁻¹' q.V) := by
    ext u
    constructor
    · intro hu
      refine ⟨g⁻¹ • u,?_,smul_inv_smul _ _⟩
      change (g⁻¹ • u).toStable ∈ q.V
      rw [Roots.smul_stable]
      exact hu
    · rintro ⟨v,hv,rfl⟩
      change g⁻¹ • (g • v).toStable ∈ q.V
      rw [Roots.smul_stable,inv_smul_smul]
      exact hv
  rw [e]
  exact h.image (continuous_const_smul g)

end Patch

section Exists

theorem patch_of_flat {V : Set (Stable m r)} (hV : IsOpen V) {f : Roots m r → Bar m r}
    (hf : (bars m r).FlatOn f (Roots.toStable ⁻¹' V))
    (hc : IsPathConnected (Roots.toStable ⁻¹' V : Set (Roots m r))) {u₀ : Roots m r}
    (hu : u₀.toStable ∈ V) {x : Bar m r} (hx : Marked x u₀) :
    ∃ q : Patch m r, q.V = V ∧ q.f u₀ = x := by
  have flat : (bars m r).FlatOn (fun u => x * (f u₀)⁻¹ * f u) (Roots.toStable ⁻¹' V) := by
    intro u h
    filter_upwards [hf u h] with v hv
    rw [hv,← mul_assoc]
  have start : x * (f u₀)⁻¹ * f u₀ = x := inv_mul_cancel_right _ _
  refine ⟨⟨V,fun u => x * (f u₀)⁻¹ * f u,hV,flat,fun v hv => ?_⟩,rfl,start⟩
  refine Marked.spread hc.isConnected.isPreconnected flat hu hv ?_
  rw [start]
  exact hx

theorem exists_planar_patch {n : ℕ} {y : Stable (n+2) r} (hy : y.val ∈ planar (n+2))
    {N : Set (Stable (n+2) r)} (hN : N ∈ 𝓝 y) : ∃ q : Patch (n+2) r, y ∈ q.V ∧ q.V ⊆ N ∧
      IsPathConnected (Roots.toStable ⁻¹' q.V : Set (Roots (n+2) r)) := by
  obtain ⟨c,hc⟩ := exists_frame (proper_of_planar hy)
  obtain ⟨B,h₁,h₂⟩ := exists_box hc hN
  obtain ⟨f,hf⟩ := B.exists_flat
  obtain ⟨u₀,hu⟩ := B.open_connected.nonempty
  obtain ⟨x,hx⟩ := exists_marked u₀
  obtain ⟨q,e,-⟩ := patch_of_flat B.V_open hf B.open_connected hu hx
  exact ⟨q,e ▸ h₁,e ▸ h₂,e ▸ B.open_connected⟩

theorem roots_subsingleton (h : m ≤ 1) : Subsingleton (Roots m r) :=
  ⟨fun u v => Roots.ext fun i j => by
    have e : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [e,u.diag,v.diag]⟩

/-- Labels exist over small neighborhoods with connected open part. -/
theorem exists_patch (y : Stable m r) {N : Set (Stable m r)} (hN : N ∈ 𝓝 y) :
    ∃ q : Patch m r, y ∈ q.V ∧ q.V ⊆ N ∧
      IsPathConnected (Roots.toStable ⁻¹' q.V : Set (Roots m r)) := by
  match m, y, N, hN with
  | n+2, y, N, hN =>
    obtain ⟨b,hb⟩ := exists_planar y
    have hN' : (fun z => b⁻¹ • z) ⁻¹' N ∈ 𝓝 (b • y) := by
      refine (continuous_const_smul b⁻¹).continuousAt.preimage_mem_nhds ?_
      rwa [inv_smul_smul]
    obtain ⟨q,h₁,h₂,h₃⟩ := exists_planar_patch hb hN'
    refine ⟨q.smul b⁻¹,?_,?_,q.smul_connected _ h₃⟩
    · change b⁻¹⁻¹ • y ∈ q.V
      rwa [inv_inv]
    · intro z hz
      change b⁻¹⁻¹ • z ∈ q.V at hz
      rw [inv_inv] at hz
      have := h₂ hz
      rwa [Set.mem_preimage,inv_smul_smul] at this
  | 0, y, N, hN => exact small (by omega) y hN
  | 1, y, N, hN => exact small le_rfl y hN
where
  small {m : ℕ} (h : m ≤ 1) (y : Stable m r) {N : Set (Stable m r)} (hN : N ∈ 𝓝 y) :
      ∃ q : Patch m r, y ∈ q.V ∧ q.V ⊆ N ∧
        IsPathConnected (Roots.toStable ⁻¹' q.V : Set (Roots m r)) := by
    have := roots_subsingleton (r := r) h
    obtain ⟨V,hV,o,hy⟩ := mem_nhds_iff.mp hN
    obtain ⟨u,hu⟩ := dense_open.exists_mem_open o ⟨y,hy⟩
    obtain ⟨x,hx⟩ := exists_marked u
    have one (v : Roots m r) : (bars m r).val u v = 1 := by
      rw [Subsingleton.elim v u]
      exact (bars m r).self u
    refine ⟨⟨V,fun _ => x,o,fun v _ => Eventually.of_forall fun w => ?_,fun v _ => ?_⟩,hy,hV,?_⟩
    · rw [Subsingleton.elim v u,one,mul_one]
    · rw [Subsingleton.elim v u]; exact hx
    · exact ⟨u,hu,fun {v} _ => by rw [Subsingleton.elim v u]; exact JoinedIn.refl hu⟩

end Exists

end LeanK6.PeriodMaps.Spheres
end
