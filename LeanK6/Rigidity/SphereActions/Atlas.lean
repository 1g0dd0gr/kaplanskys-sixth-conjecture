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

public import LeanK6.Rigidity.SphereActions.Chart
public import LeanK6.Rigidity.SphereActions.Action
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section

set_option autoImplicit false

/-! §4.1. The compact space of stable spheres is a complex manifold. Every
stable sphere is carried by a braid to one whose clusters are intervals,
where the root charts are defined, and the changes of coordinates are
holomorphic. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Finset
open scoped Manifold ContDiff
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

namespace Frame
variable {n r : ℕ} (c : Frame n r)

theorem climb_contDiff (b a : Fin (n+1)) :
    ContDiff ℂ ⊤ fun t : Fin (n+1) → ℂ => climb c.order t b a :=
  contDiff_prod fun k _ => contDiff_apply ℂ (fun _ : Fin (n+1) => ℂ) k

theorem total_contDiff (i j : Fin (n+2)) : ContDiff ℂ ⊤ (c.total i j) :=
  ContDiff.sum fun _ _ => (c.climb_contDiff _ _).pow r

variable {c} {t : Fin (n+1) → ℂ} (ht : t ∈ c.domain)
include ht

theorem branch_contDiffAt {i j : Fin (n+2)} (h : i < j) : ContDiffAt ℂ ⊤ (c.branch i j) t :=
  (c.smooth i j _ (ht i j h)).comp t (c.total_contDiff i j).contDiffAt

theorem size_contDiffAt {a b : Fin (n+2)} (i j : Fin (n+2)) (h : a < b) :
    ContDiffAt ℂ ⊤ (c.size i j a b) t :=
  (c.climb_contDiff _ _).contDiffAt.mul (branch_contDiffAt ht h)

/-- The finite ratios are holomorphic functions of the coordinates. -/
theorem value_contDiffAt {i j k : Fin (n+2)} (h : c.point t i j k ≠ OnePoint.infty) :
    ContDiffAt ℂ ⊤ (fun t => value (c.point t i j k)) t := by
  by_cases e : i = j ∨ i = k
  · have : (fun t => value (c.point t i j k)) = fun _ => 0 := by
      funext t
      rw [point,ite_eq_left e,value_coe]
    rw [this]
    exact contDiffAt_const
  · rw [point,ite_eq_right e] at h
    have q := e
    push Not at q
    have nz : c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t ≠ 0 := by
      intro z
      rw [z,quot,ite_eq_left rfl] at h
      exact h rfl
    have cont := size_continuousAt ht (min i (min j k)) (max i (max j k)) (min_lt_max' q.2)
    have ev : (fun t => value (c.point t i j k)) =ᶠ[𝓝 t] fun t =>
        c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) t /
          c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) t := by
      filter_upwards [cont.eventually_ne nz] with s hs
      rw [point,ite_eq_right e,quot_of_ne hs,value_coe]
    exact ((size_contDiffAt ht _ _ (min_lt_max' q.1)).div
      (size_contDiffAt ht _ _ (min_lt_max' q.2)) nz).congr_of_eventuallyEq ev

theorem point_proper : Proper (c.point t) := by
  intro i k j hk hj
  constructor
  · by_cases e : i = k ∨ i = j
    · rw [point,ite_eq_left e]
      exact OnePoint.coe_ne_infty _
    · rw [point,ite_eq_right e,min_eq_left (le_min hk (hk.trans hj)),max_eq_right hj,
        max_eq_right (hk.trans hj),min_eq_left (hk.trans hj)]
      push Not at e
      rw [quot_of_ne (size_self ht (lt_of_le_of_ne (hk.trans hj) e.2))]
      exact OnePoint.coe_ne_infty _
  · by_cases e : j = k ∨ j = i
    · rw [point,ite_eq_left e]
      exact OnePoint.coe_ne_infty _
    · rw [point,ite_eq_right e,min_eq_right hk,max_eq_left hk,min_eq_right (hk.trans hj),
        max_eq_left hj,max_eq_left (hk.trans hj)]
      push Not at e
      rw [quot_of_ne (size_self ht (lt_of_le_of_ne (hk.trans hj) e.2.symm))]
      exact OnePoint.coe_ne_infty _

omit ht

section Inverse
variable [NeZero r] (c) (v₀ : Stable (n+2) r)

open Classical in
/-- The stable sphere with given coordinates. -/
def sphere (t : Fin (n+1) → ℂ) : Stable (n+2) r :=
  if h : c.point t ∈ stable (n+2) r then ⟨c.point t,h⟩ else v₀

variable {c}

theorem sphere_val (ht : t ∈ c.domain) : (c.sphere v₀ t).val = c.point t := by
  rw [sphere,dite_eq_left (point_stable ht)]

theorem sphere_continuousAt (ht : t ∈ c.domain) : ContinuousAt (c.sphere v₀) t := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  refine (point_continuousAt ht).congr ?_
  filter_upwards [c.domain_open.mem_nhds ht] with s hs
  exact (sphere_val v₀ hs).symm

theorem sphere_roots (ht : t ∈ c.domain) (hz : ∀ k, t k ≠ 0) :
    c.sphere v₀ t = (roots ht hz).toStable :=
  Subtype.ext ((sphere_val v₀ ht).trans (ratio_roots ht hz).symm)

theorem sphere_share (ht : t ∈ c.domain) {i j : Fin (n+2)} (h : i < j) :
    share (c.sphere v₀ t).val i j (top c.order i j) = (c.branch i j t)⁻¹ := by
  refine agree_coord (c := c) (f := fun t => share (c.sphere v₀ t).val i j (top c.order i j))
    (g := fun t => (c.branch i j t)⁻¹) (fun t ht => ?_)
    (fun t ht => (branch_continuousAt ht h).inv₀ (branch_ne ht h)) (fun t ht hz => ?_) ht
  · have p : Proper (c.sphere v₀ t).val := by
      rw [sphere_val v₀ ht]
      exact point_proper ht
    exact ContinuousAt.comp (g := fun v : Stable (n+2) r => share v.val i j (top c.order i j))
      (share_continuousAt p (top_mem c.order h)) (sphere_continuousAt v₀ ht)
  · change share (c.sphere v₀ t).val i j (top c.order i j) = (c.branch i j t)⁻¹
    rw [sphere_roots v₀ ht hz]
    change share (roots ht hz).ratio i j (top c.order i j) = _
    have e : top c.order (top c.order i j).castSucc (top c.order i j).succ = top c.order i j := by
      refine top_eq Fin.castSucc_lt_succ c.inj (mem_gaps.mpr ⟨le_rfl,Nat.lt_succ_self _⟩) ?_
      intro l hl
      rw [mem_gaps,Fin.val_castSucc,Fin.val_succ] at hl
      rw [show l = top c.order i j from Fin.ext (by omega)]
    rw [share_ratio _ (top_mem c.order h),roots_w ht hz h,roots_w ht hz Fin.castSucc_lt_succ,
      branch_gap ht,e,mul_one,div_mul_cancel_left₀ (climb_ne hz _ _)]

theorem sphere_region (ht : t ∈ c.domain) : c.sphere v₀ t ∈ c.region := by
  refine ⟨?_,fun i j h => ?_⟩
  · rw [sphere_val v₀ ht]
    exact point_proper ht
  · rw [sphere_share v₀ ht h,inv_inv]
    exact branch_mem ht h

/-- Recovery of the specified coordinates from the sphere. -/
theorem coord_sphere (ht : t ∈ c.domain) {a : Fin (n+1)} (ha : a ≠ c.peak) :
    c.coord (c.sphere v₀ t).val a = t a := by
  refine agree_coord (c := c) (f := fun t => c.coord (c.sphere v₀ t).val a) (g := fun t => t a)
    (fun t ht => ?_) (fun t _ => (continuous_apply a).continuousAt) (fun t ht hz => ?_) ht
  · have h₁ := coord_continuousAt (sphere_region v₀ ht)
    have h₂ : ContinuousAt (fun t => c.coord (c.sphere v₀ t).val) t :=
      ContinuousAt.comp (g := fun v : Stable (n+2) r => c.coord v.val) h₁
        (sphere_continuousAt v₀ ht)
    exact (continuousAt_pi.mp h₂) a
  · change c.coord (c.sphere v₀ t).val a = t a
    rw [sphere_roots v₀ ht hz]
    change c.coord (roots ht hz).ratio a = t a
    have e (a : Fin (n+1)) : top c.order a.castSucc a.succ = a := by
      refine top_eq Fin.castSucc_lt_succ c.inj (mem_gaps.mpr ⟨le_rfl,Nat.lt_succ_self _⟩) ?_
      intro l hl
      rw [mem_gaps,Fin.val_castSucc,Fin.val_succ] at hl
      rw [show l = a from Fin.ext (by omega)]
    have nx := c.parent_next ha
    rw [c.coord_ratio _ ha,roots_w ht hz Fin.castSucc_lt_succ,roots_w ht hz Fin.castSucc_lt_succ,
      branch_gap ht,branch_gap ht,e,e,mul_one,mul_one,
      climb_mul t nx.2.1 (c.peak_le _),mul_div_cancel_left₀ _ (climb_ne hz _ _),
      climb_next t c.inj nx]

variable (c)

/-- All coordinates, with the largest gap normalized to one. -/
def extend (x : Fin n → ℂ) : Fin (n+1) → ℂ := c.peak.insertNth (α := fun _ => ℂ) 1 x

theorem extend_peak (x : Fin n → ℂ) : c.extend x c.peak = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _

theorem extend_apply (x : Fin n → ℂ) (a : Fin n) : c.extend x (c.peak.succAbove a) = x a :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) _ _ _ _

theorem extend_contDiff : ContDiff ℂ ⊤ c.extend := by
  refine contDiff_pi.mpr fun a => ?_
  rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
  · have : (fun x => c.extend x c.peak) = fun _ => 1 := funext c.extend_peak
    rw [this]
    exact contDiff_const
  · have : (fun x => c.extend x (c.peak.succAbove b)) = fun x => x b :=
      funext fun x => c.extend_apply x b
    rw [this]
    exact contDiff_apply ℂ (fun _ : Fin n => ℂ) b

theorem extend_coord (v : Ratios (n+2)) :
    c.extend (fun a => c.coord v (c.peak.succAbove a)) = c.coord v := by
  funext a
  rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
  · rw [extend_peak,coord,ite_eq_left rfl]
  · rw [extend_apply]

/-- The root chart. -/
def chart : OpenPartialHomeomorph (Stable (n+2) r) (Fin n → ℂ) where
  toFun v := fun a => c.coord v.val (c.peak.succAbove a)
  invFun x := c.sphere v₀ (c.extend x)
  source := c.region
  target := c.extend ⁻¹' c.domain
  map_source' v hv := by
    change c.extend _ ∈ c.domain
    rw [extend_coord]
    exact coord_domain hv
  map_target' x hx := sphere_region v₀ hx
  left_inv' v hv := by
    change c.sphere v₀ (c.extend _) = v
    rw [extend_coord]
    exact Subtype.ext ((sphere_val v₀ (coord_domain hv)).trans (point_coord hv))
  right_inv' x hx := funext fun a => by
    change c.coord (c.sphere v₀ (c.extend x)).val (c.peak.succAbove a) = x a
    rw [coord_sphere v₀ hx (Fin.succAbove_ne _ _),extend_apply]
  open_source := c.region_open
  open_target := c.domain_open.preimage c.extend_contDiff.continuous
  continuousOn_toFun v hv := (continuousAt_pi.mpr fun a =>
    (continuousAt_pi.mp (coord_continuousAt hv)) (c.peak.succAbove a)).continuousWithinAt
  continuousOn_invFun x hx := (ContinuousAt.comp (g := c.sphere v₀) (sphere_continuousAt v₀ hx)
    c.extend_contDiff.continuous.continuousAt).continuousWithinAt

end Inverse
end Frame
end LeanK6.PeriodMaps.Spheres
end
