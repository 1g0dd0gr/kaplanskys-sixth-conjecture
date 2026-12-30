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
public import LeanK6.SphereIntegrality.ComplexAnalysis.SweepDirection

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
open Set Metric
open scoped Classical
namespace ComplexAnalysis
variable {ι : Type} [Fintype ι] {c : ι → ℝ → ℝ} {s t x y r b : ℝ} {L : ι → Prop}

theorem spread {X Y : Type} [TopologicalSpace X] {U : Set X} {f : X → Y}
    (k : IsPreconnected U) (l : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x)
    {u v : X} (a : u ∈ U) (b : v ∈ U) : f u = f v := by
  let _ := isPreconnected_iff_preconnectedSpace.mp k
  have e : IsLocallyConstant (U.domRestrict f) := by
    intro W
    apply isOpen_iff_mem_nhds.mpr
    intro w m
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (l _ w.property)] with p d
    exact (show f p.val ∈ W from d.symm ▸ (show f w.val ∈ W from m))
  exact e.apply_eq_of_preconnectedSpace ⟨u,a⟩ ⟨v,b⟩

def FreeLine (c : ι → ℝ → ℝ) (s x : ℝ) := ∀ i, c i s ≠ x

def gap (c : ι → ℝ → ℝ) (L : ι → Prop) (r s : ℝ) : Set ℝ :=
  {x | |x| < r ∧ ∀ i, (L i → c i s < x) ∧ (¬ L i → x < c i s)}

omit [Fintype ι] in
theorem gap_free (k : x ∈ gap c L r s) : FreeLine c s x := by
  intro i
  by_cases u : L i
  · exact ((k.2 i).1 u).ne
  exact ((k.2 i).2 u).ne'

omit [Fintype ι] in
theorem gap_convex (c : ι → ℝ → ℝ) (L : ι → Prop) (r s : ℝ) : Convex ℝ (gap c L r s) := by
  intro x a y d u v p q e
  refine ⟨abs_lt.mpr (convex_Ioo _ _ (abs_lt.mp a.1) (abs_lt.mp d.1) p q e),fun i => ?_⟩
  exact ⟨fun m => convex_Ioi (c i s) ((a.2 i).1 m) ((d.2 i).1 m) p q e,
    fun m => convex_Iio (c i s) ((a.2 i).2 m) ((d.2 i).2 m) p q e⟩

theorem gap_near (a : ∀ i, ContinuousAt (c i) s) (k : x ∈ gap c L r s) :
    ∀ᶠ t in 𝓝 s, x ∈ gap c L r t := by
  have d (i) : ∀ᶠ t in 𝓝 s, (L i → c i t < x) ∧ (¬L i → x < c i t) := by
    by_cases m : L i
    · exact ((a i).eventually (gt_mem_nhds ((k.2 i).1 m))).mono
        (fun _ v => ⟨fun _ => v,fun j => (j m).elim⟩)
    exact ((a i).eventually (lt_mem_nhds ((k.2 i).2 m))).mono
      (fun _ v => ⟨fun j => (m j).elim,fun _ => v⟩)
  exact (eventually_all.mpr d).mono fun _ h => ⟨k.1,h⟩

theorem gap_exists (p : 0 < r) (h : ∀ i, |c i s| < r)
    (k : ∀ i j, L i → ¬L j → c i s < c j s) : (gap c L r s).Nonempty := by
  let V := insert r ((Finset.univ.filter (fun i => ¬L i)).image (fun i => c i s))
  let U := insert (-r) ((Finset.univ.filter L).image (fun i => c i s))
  obtain ⟨u,m,t⟩ := U.exists_max_image id (Finset.insert_nonempty ..)
  obtain ⟨v,n,l⟩ := V.exists_min_image id (Finset.insert_nonempty ..)
  have e : u < v := by
    simp only [U,V,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at m n
    rcases m with rfl|⟨i,a,rfl⟩ <;> rcases n with rfl|⟨j,d,rfl⟩
    · linarith
    · exact (abs_lt.mp (h _)).1
    · exact (abs_lt.mp (h _)).2
    exact k _ _ a d
  obtain ⟨x,a,d⟩ := exists_between e
  refine ⟨x,abs_lt.mpr ⟨lt_of_le_of_lt (t (-r) (Finset.mem_insert_self ..)) a,
    d.trans_le (l r (Finset.mem_insert_self ..))⟩,fun i => ?_⟩
  exact ⟨fun m => lt_of_le_of_lt (t (c i s) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)))) a,
    fun n => d.trans_le (l (c i s) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))))⟩

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
