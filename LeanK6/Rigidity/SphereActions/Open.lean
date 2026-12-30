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

public import LeanK6.Rigidity.SphereActions.Manifold
public import LeanK6.Rigidity.SphereActions.Cluster
public import LeanK6.Rigidity.Cohomology.Geometry.GeoEndpoints

@[expose] public section

set_option autoImplicit false

/-! §4.1. The space of open spheres with the r-th roots of the differences
of their marks. The braids of the marks act on it, and the transport of the
labelled configurations is invariant under this action. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

variable {m r : ℕ}

/-- The pullback of a transport. -/
def Step.comap {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Group G] (τ : Step B G)
    {H : A → B} (hH : Continuous H) : Step A G where
  val x y := τ.val (H x) (H y)
  germ a := by
    filter_upwards [(hH.tendsto a).eventually (τ.germ (H a))] with x hx
    exact (hH.tendsto x).eventually hx

namespace Roots

theorem ext {u v : Roots m r} (h : ∀ i j, u.w i j = v.w i j) : u = v := by
  have h' : u.w = v.w := funext fun i => funext fun j => h i j
  cases u
  cases v
  cases h'
  rfl

instance : TopologicalSpace (Roots m r) := .induced Roots.w inferInstance

theorem w_continuous (i j : Fin m) : Continuous fun u : Roots m r => u.w i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_induced_dom)

theorem continuous_of {Z : Type*} [TopologicalSpace Z] {f : Z → Roots m r}
    (h : ∀ i j, Continuous fun z => (f z).w i j) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => h i j)

theorem continuousAt_of {Z : Type*} [TopologicalSpace Z] {f : Z → Roots m r} {z : Z}
    (h : ∀ i j, ContinuousAt (fun z => (f z).w i j) z) : ContinuousAt f z := by
  rw [Topology.IsInducing.continuousAt_iff (g := Roots.w) ⟨rfl⟩]
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => h i j

theorem toStable_continuous : Continuous (toStable (m := m) (r := r)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
    continuous_pi fun k => ?_) _
  refine OnePoint.continuous_coe.comp ?_
  by_cases h : i = k
  · subst h
    have e : (fun u : Roots m r => u.w i j / u.w i i) = fun _ => 0 := by
      funext u
      rw [u.diag,div_zero]
    rw [e]
    exact continuous_const
  · exact (w_continuous i j).div (w_continuous i k) fun u => u.ne i k h

section Conf
variable [NeZero r]

/-- The marks, with the first one at the origin. -/
def confVal (u : Roots m r) (i : Fin m) : ℂ := u.w ⟨0,i.pos⟩ i ^ r

theorem confVal_sub (u : Roots m r) {i j : Fin m} (h : i ≤ j) :
    u.confVal j - u.confVal i = u.w i j ^ r :=
  sub_eq_of_eq_add' (u.add ⟨0,i.pos⟩ i j (Fin.mk_le_of_le_val (Nat.zero_le _)) h).symm

theorem confVal_injective (u : Roots m r) : Function.Injective u.confVal := by
  have key : ∀ i j : Fin m, i < j → u.confVal i ≠ u.confVal j := by
    intro i j h e
    have := u.confVal_sub h.le
    rw [e,sub_self] at this
    exact pow_ne_zero r (u.ne i j h.ne) this.symm
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key i j h)
  · exact h
  · exact absurd e.symm (key j i h)

/-- The configuration of the marks. -/
def conf (u : Roots m r) : Conf m := ⟨u.confVal,u.confVal_injective⟩

theorem conf_sub (u : Roots m r) {i j : Fin m} (h : i ≤ j) :
    u.conf.val j - u.conf.val i = u.w i j ^ r := u.confVal_sub h

theorem conf_continuous : Continuous (conf (m := m) (r := r)) :=
  Continuous.subtype_mk (continuous_pi fun i => (w_continuous _ i).pow r) _

/-- Braids act on the roots. -/
instance action : MulAction (Disk m) (Roots m r) where
  smul b u := u.move r (windings m b) (honest_windings b)
  one_smul u := ext fun i j => by
    change ((turn r ^ total (windings m 1).left.toAdd i j : ℂˣ) : ℂ) *
      u.w ((windings m 1).right⁻¹ i) ((windings m 1).right⁻¹ j) = _
    rw [map_one]
    change ((turn r ^ (0+0 : ℤ) : ℂˣ) : ℂ) * u.w i j = _
    rw [add_zero,zpow_zero,Units.val_one,one_mul]
  mul_smul b c u := ext fun i j => by
    change ((turn r ^ total (windings m (b*c)).left.toAdd i j : ℂˣ) : ℂ) *
      u.w ((windings m (b*c)).right⁻¹ i) ((windings m (b*c)).right⁻¹ j) =
      ((turn r ^ total (windings m b).left.toAdd i j : ℂˣ) : ℂ) *
        (((turn r ^ total (windings m c).left.toAdd ((windings m b).right⁻¹ i)
          ((windings m b).right⁻¹ j) : ℂˣ) : ℂ) *
        u.w ((windings m c).right⁻¹ ((windings m b).right⁻¹ i))
          ((windings m c).right⁻¹ ((windings m b).right⁻¹ j)))
    rw [map_mul,right_inv_mul,right_inv_mul]
    have t : total (windings m b * windings m c).left.toAdd i j =
        total (windings m b).left.toAdd i j + total (windings m c).left.toAdd
          ((windings m b).right⁻¹ i) ((windings m b).right⁻¹ j) := by
      rw [total,left_mul,left_mul,total,total]
      ring
    rw [t,zpow_add,Units.val_mul,mul_assoc]

theorem smul_w (b : Disk m) (u : Roots m r) (i j : Fin m) : (b • u).w i j =
    ((turn r ^ total (windings m b).left.toAdd i j : ℂˣ) : ℂ) *
      u.w ((windings m b).right⁻¹ i) ((windings m b).right⁻¹ j) := rfl

theorem smul_stable (b : Disk m) (u : Roots m r) : (b • u).toStable = b • u.toStable :=
  Subtype.ext (u.move_ratio r _ _)

instance : ContinuousConstSMul (Disk m) (Roots m r) where
  continuous_const_smul _ := continuous_of fun _ _ => continuous_const.mul (w_continuous _ _)

end Conf
end Roots

/-- The permutation underlying `windings m b` is `positions m b`. -/
theorem windings_right (b : Disk m) : (windings m b).right = positions m b := by
  induction b using disk_induction with
  | one => rw [map_one,map_one]; rfl
  | atom i =>
    by_cases h : i+1 < m
    · rw [windings_gen,edge_project ⟨i,h⟩,Cable.crossing,dite_eq_left h]
      rfl
    · rw [(relations m).small i (by omega),map_one,map_one]
      rfl
  | inv g ih => rw [map_inv,map_inv,SemidirectProduct.inv_right,ih]
  | mul g h ih ik => rw [map_mul,map_mul,SemidirectProduct.mul_right,ih,ik]

namespace Roots
variable [NeZero r]

/-- A braid relabels the marks up to a translation. -/
theorem conf_smul (b : Disk m) (u : Roots m r) (i j : Fin m) :
    (b • u).conf.val j - (b • u).conf.val i =
      u.conf.val ((positions m b)⁻¹ j) - u.conf.val ((positions m b)⁻¹ i) := by
  have key : ∀ i j : Fin m, i < j → (b • u).conf.val j - (b • u).conf.val i =
      u.conf.val ((positions m b)⁻¹ j) - u.conf.val ((positions m b)⁻¹ i) := by
    intro i j h
    rw [conf_sub _ h.le,smul_w,mul_pow,turn_zpow,← windings_right]
    have ne : (windings m b).right⁻¹ i ≠ (windings m b).right⁻¹ j :=
      fun q => h.ne ((windings m b).right⁻¹.injective q)
    by_cases e : (windings m b).right⁻¹ i < (windings m b).right⁻¹ j
    · rw [ite_eq_left ((honest_windings b i j h).mpr e),one_mul,conf_sub _ e.le]
    · rw [ite_eq_right (fun q => e ((honest_windings b i j h).mp q)),u.symm,neg_one_mul,
        ← conf_sub _ (not_lt.mp e),neg_sub]
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · rw [h,sub_self,sub_self]
  · rw [← neg_sub,key j i h,neg_sub]

theorem rank_smul (b : Disk m) (u : Roots m r) :
    rank (b • u).conf = positions m b * rank u.conf := by
  have e : rank (b • u).conf = rank (permute (positions m b)⁻¹ u.conf) :=
    rank_ext fun i j => by
      rw [conf_smul]
      rfl
  rw [e,rank_permute,inv_inv]

theorem cross_smul (b : Disk m) (u v : Roots m r) :
    cross (b • u).conf (b • v).conf = cross u.conf v.conf := by
  rw [cross,rank_smul,rank_smul,mul_inv_rev,mul_assoc,inv_mul_cancel_left,cross]

end Roots

variable (m r) in
/-- The transport of the labels along open spheres. -/
def track [NeZero r] : Step (Roots m r) (Disk m) := (crossing m).comap Roots.conf_continuous

theorem track_val [NeZero r] (u v : Roots m r) : (track m r).val u v = cross u.conf v.conf := rfl

theorem track_smul [NeZero r] (b : Disk m) (u v : Roots m r) :
    (track m r).val (b • u) (b • v) = (track m r).val u v := u.cross_smul b v

end LeanK6.PeriodMaps.Spheres
end
