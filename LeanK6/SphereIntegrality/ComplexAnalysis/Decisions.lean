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
public import LeanK6.SphereIntegrality.ComplexAnalysis.MomentMatrices

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module Finset
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} {c z w : ℂ} {R : ℝ} {f b : E × ℂ → ℂ}

def Same (s : Finset (E → ℂ)) (y z : E) := ∀ l ∈ s, l y = 0 ↔ l z = 0

def Decided {Y : Type} (F : E → Y) (x : E) : Prop :=
  ∃ s : Finset (E → ℂ), (∀ l ∈ s, Hol l x) ∧
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, Same s y z → F y = F z

namespace Decided
variable {Y Z : Type} {F : E → Y} {G : E → Z}

theorem map (k : Decided F x) (g : Y → Z) : Decided (fun y => g (F y)) x := by
  obtain ⟨s,h,U,u,a⟩ := k
  exact ⟨s,h,U,u,fun _ e _ m b => congrArg g (a _ e _ m b)⟩

theorem pair (k : Decided F x) (l : Decided G x) : Decided (fun y => (F y,G y)) x := by
  obtain ⟨s,h,U,u,a⟩ := k
  obtain ⟨t,p,V,v,d⟩ := l
  refine ⟨s ∪ t,fun i r => (mem_union.mp r).elim (h i) (p i),_,inter_mem u v,?_⟩
  exact fun y e z m b => Prod.ext (a y e.1 z m.1 fun _ r => b _ (mem_union_left _ r))
    (d y e.2 z m.2 fun _ r => b _ (mem_union_right _ r))

theorem congr {F' : E → Y} (k : Decided F x) (l : F =ᶠ[𝓝 x] F') : Decided F' x := by
  obtain ⟨s,h,U,u,a⟩ := k
  exact ⟨s,h,_,inter_mem u l,fun _ e _ m b => (Eq.symm e.2).trans ((a _ e.1 _ m.1 b).trans m.2)⟩

theorem const (a : Y) : Decided (fun _ => a) x :=
  ⟨∅,by simp,_,univ_mem,fun _ _ _ _ _ => rfl⟩

theorem sub {F G : E → ℕ} (k : Decided F x) (l : Decided G x) :
    Decided (fun y => F y-G y) x := (k.pair l).map fun t => t.1-t.2

theorem punctured {F : ℂ → Y} (k : Decided F z) : ∃ d, ∀ᶠ y in 𝓝[≠] z, F y = d := by
  obtain ⟨s,h,U,u,t⟩ := k
  have v (f) (hf : f ∈ s) : ∀ᶠ y in 𝓝[≠] z, f y = 0 ↔ ∀ᶠ a in 𝓝 z, f a = 0 := by
    rcases (h f hf).analytic.eventually_eq_zero_or_eventually_ne_zero with l|l
    · filter_upwards [mem_nhdsWithin_of_mem_nhds l] with _ e using iff_of_true e l
    filter_upwards [l] with _ e
    exact iff_of_false e fun w => ((l.and (w.filter_mono nhdsWithin_le_nhds)).exists.elim
      fun _ a => a.1 a.2)
  have w := Eventually.and (show ∀ᶠ a in 𝓝[≠] z, a ∈ U from mem_nhdsWithin_of_mem_nhds u) ((eventually_all_finset s).mpr v)
  obtain ⟨p,m,a⟩ := w.exists
  exact ⟨F p,w.mono fun y e => t y e.1 p m (fun i hi => (e.2 i hi).trans (a i hi).symm)⟩

end Decided

def activeRoots (f b : ℂ → ℂ) (c : ℂ) (R : ℝ) := (zeros f c R).filter fun z => b z ≠ 0

def moments (f b : ℂ → ℂ) (c : ℂ) (R : ℝ) (j : ℕ) :=
  sumZeros f c R (fun t => b t * t^j)

variable {φ β : ℂ → ℂ} {k : ℕ}

theorem moment_sum (φ β : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    moments φ β c R = sums (fun z : ↥(activeRoots φ β c R) => z.val)
      (fun z => (analyticOrderNatAt φ z.val : ℂ) * β z.val) := by
  funext j
  rw [moments,sumZeros,sums,Finset.sum_coe_sort (activeRoots φ β c R)
    (fun z => (analyticOrderNatAt φ z : ℂ) * β z * z ^ j),activeRoots,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases t : β z = 0 <;> simp [t,mul_assoc]

theorem count_ge (h : (hankel k (moments φ β c R)).det ≠ 0) :
    k ≤ (activeRoots φ β c R).card := by
  rw [moment_sum] at h
  simpa only [Fintype.card_coe] using hankel_rank h

theorem count_top (k : Disc φ c R) (β : ℂ → ℂ) :
    (hankel (activeRoots φ β c R).card (moments φ β c R)).det ≠ 0 := by
  rw [moment_sum,hankel_exact (Fintype.card_coe _)]
  refine ⟨Subtype.val_injective,fun i => ?_⟩
  obtain ⟨h,m⟩ := mem_filter.mp i.property
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (k.mult_pos h).ne') m

theorem decided_count [FiniteDimensional ℂ E] (h : Tube f x c R)
    (t : ∀ z ∈ closedBall c R, Hol b (x,z)) :
    Decided (fun y => (activeRoots (fiber f y) (fiber b y) c R).card) x := by
  let D := fun k y => (hankel k (moments (fiber f y) (fiber b y) c R)).det
  let n := nr (fiber f x) c R
  let L := Finset.range (n+1)
  refine ⟨L.image D,?_,_,inter_mem h.near h.nr_constant,?_⟩
  · intro l hl
    obtain ⟨d,_,rfl⟩ := mem_image.mp hl
    exact hol_hankel (fun j => h.hol_sum (b := fun p => b p * p.2 ^ j)
      fun z hz => (t z hz).mul (Hol.snd.pow j)) d
  have r (y) (a : Tube f y c R) (m : nr (fiber f y) c R = n) :
      (activeRoots (fiber f y) (fiber b y) c R).card ∈ L := mem_range.mpr (Nat.lt_succ_of_le
        ((card_filter_le _ _).trans (a.disc.card_le.trans_eq m)))
  intro y u z v e
  exact le_antisymm
    (count_ge (mt (e _ (mem_image_of_mem D (r y u.1 u.2))).mpr (count_top u.1.disc (fiber b y))))
    (count_ge (mt (e _ (mem_image_of_mem D (r z v.1 v.2))).mp (count_top v.1.disc (fiber b z))))

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
