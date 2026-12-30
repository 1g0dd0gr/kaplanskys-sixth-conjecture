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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Branches
public import LeanK6.SphereIntegrality.ComplexAnalysis.Elimination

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

namespace Tube
variable (h : Tube f x c R)
include h

theorem localize (m : z ∈ zeros (fiber f x) c R) :
    ∃ r, Tube f x z r ∧ closedBall z r ⊆ ball c R ∧
      ∀ w ∈ closedBall z r, f (x,w) = 0 → w = z := by
  let B := (zeros (fiber f x) c R).erase z
  have l : (B : Set ℂ)ᶜ ∈ 𝓝 z :=
    B.finite_toSet.isClosed.isOpen_compl.mem_nhds (show z ∉ B from notMem_erase _ _)
  obtain ⟨r,a,u⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds (h.disc.interior m)) l)
  have q (w) (mw : w ∈ closedBall z r) (e : f (x,w) = 0) : w = z := by
    by_contra n
    exact (u mw).2 (show w ∈ B from mem_erase.mpr
      ⟨n,h.disc.mem.mpr ⟨ball_subset_closedBall (u mw).1,e⟩⟩)
  refine ⟨r,⟨a,fun _ t => h.inside _ (ball_subset_closedBall (u t).1),?_⟩,fun _ t => (u t).1,q⟩
  intro w v e
  have d := mem_sphere.mp v
  rw [q w (sphere_subset_closedBall v) e,dist_self] at d
  exact a.ne d

theorem confined (a : ∀ w ∈ closedBall c R, f (x,w) = 0 → w = z)
    {U : Set ℂ} (u : U ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, ∀ w ∈ zeros (fiber f y) c R, w ∈ U := by
  obtain ⟨W,b,k,d⟩ := _root_.mem_nhds_iff.mp u
  have l := uniform_ne ((isCompact_closedBall c R).diff k)
    (fun _ t => h.inside _ t.1) (fun w t e => t.2 ((a w t.1 e).symm ▸ d))
  filter_upwards [l,h.near] with y v s w e
  obtain ⟨t,j⟩ := s.disc.mem.mp e
  exact b (by_contra fun n => v w ⟨t,n⟩ j)

variable [FiniteDimensional ℂ E]

theorem select (m : z ∈ zeros (fiber f x) c R) :
    ∃ g : E → ℂ, Tendsto g (𝓝 x) (𝓝 z) ∧ (∀ᶠ y in 𝓝 x, g y ∈ zeros (fiber f y) c R) ∧
    ∃ r, Tube f x z r ∧ closedBall z r ⊆ ball c R ∧
      (∀ w ∈ closedBall z r, f (x,w) = 0 → w = z) ∧
      ∀ᶠ y in 𝓝 x, g y ∈ zeros (fiber f y) z r := by
  obtain ⟨r,a,u,q⟩ := h.localize m
  let g := fun y => Classical.epsilon (fun w => w ∈ zeros (fiber f y) z r)
  have j : z ∈ zeros (fiber f x) z r :=
    a.disc.mem.mpr ⟨mem_closedBall_self a.pos.le,(h.disc.mem.mp m).2⟩
  have p := (Finset.card_pos.mpr ⟨z,j⟩).trans_le a.disc.card_le
  have k : ∀ᶠ y in 𝓝 x, g y ∈ zeros (fiber f y) z r := by
    filter_upwards [a.nr_constant] with y v
    apply Classical.epsilon_spec
    by_contra e
    have d : zeros (fiber f y) z r = ∅ := eq_empty_iff_forall_notMem.mpr (not_exists.mp e)
    rw [nr,d,sum_empty] at v
    exact p.ne v
  refine ⟨g,?_,?_,r,a,u,q,k⟩
  · intro U v
    change ∀ᶠ y in 𝓝 x, g y ∈ U
    filter_upwards [k,a.confined q v] with y d e using e _ d
  filter_upwards [k,a.near,h.near] with y d e b
  obtain ⟨w,v⟩ := e.disc.mem.mp d
  exact b.disc.mem.mpr ⟨ball_subset_closedBall (u w),v⟩

theorem hol_single {g : E → ℂ} (a : ∀ᶠ y in 𝓝 x, zeros (fiber f y) c R = {g y}) :
    Hol g x := by
  have n : 0 < nr (fiber f x) c R :=
    lt_of_lt_of_le (by rw [a.self_of_nhds,Finset.card_singleton]; exact Nat.one_pos) h.disc.card_le
  have m : (nr (fiber f x) c R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne'
  apply ((h.hol_sum (b := Prod.snd) (fun _ _ => Hol.snd)).div (Hol.const _) m).congr
  filter_upwards [a,h.nr_constant] with y t e
  simp only [sumZeros,t,sum_singleton,fiber]
  rw [← e]
  simp only [nr,t,sum_singleton] at e ⊢
  unfold nr at m
  exact mul_div_cancel_left₀ _ (by rw [← e] at m; exact m)

theorem branches (a : ∀ᶠ y in 𝓝 x,
    (zeros (fiber f y) c R).card = (zeros (fiber f x) c R).card) :
    Branches (fun y => zeros (fiber f y) c R) x := by
  let S := fun y => zeros (fiber f y) c R
  choose g k l q using (fun i : ↥(S x) => h.select i.property)
  have e := enum_near (S := S) k l a
  refine ⟨g,?_,e⟩
  intro i
  obtain ⟨r,t,u,m,w⟩ := q i
  refine ⟨t.hol_single ?_,tendsto_nhds_unique (f := g i) (l := pure x) (by
    show map (g i) (pure x) ≤ 𝓝 (g i x)
    rw [map_pure]
    exact pure_le_nhds _) ((k i).mono_left (pure_le_nhds x))⟩
  have n : ∀ᶠ y in 𝓝 x, ∀ j, g j y ∈ closedBall i.val r → j = i := by
    apply eventually_all.mpr
    intro j
    by_cases v : j = i
    · exact .of_forall fun _ _ => v
    have j0 : j.val ∉ closedBall i.val r := fun d =>
      v (Subtype.ext (m _ d (h.disc.mem.mp j.property).2))
    exact ((k j).eventually (isClosed_closedBall.isOpen_compl.eventually_mem j0)).mono
      fun _ d b => (d b).elim
  filter_upwards [w,e,n,t.near,h.near] with y v b d s p
  ext z
  rw [Finset.mem_singleton]
  constructor
  · intro j
    obtain ⟨f₁,f₂⟩ := s.disc.mem.mp j
    obtain ⟨l,rfl⟩ := (b z).mp (p.disc.mem.mpr ⟨ball_subset_closedBall (u f₁),f₂⟩)
    rw [d l f₁]
  rintro rfl
  exact v

end Tube
end ComplexAnalysis

end Tilt
end SphereIntegrality
end
