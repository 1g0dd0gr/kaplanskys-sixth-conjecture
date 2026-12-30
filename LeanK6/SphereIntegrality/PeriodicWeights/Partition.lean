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
public import LeanK6.SphereIntegrality.WeightProfiles.Primitive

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}

theorem compact_bound {Y : Type} [TopologicalSpace Y] {L : Set Y} (h : IsCompact L)
    (f : Y → ℝ) (b : ∀ p ∈ L, ∃ c, ∀ᶠ y in 𝓝 p, f y ≤ c) :
    ∃ C > 0, ∀ p ∈ L, f p ≤ C := by
  apply h.induction_on (p := fun A => ∃ C > 0, ∀ p ∈ A, f p ≤ C)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s t e ⟨c,a,k⟩
    exact ⟨c,a,fun p hp => k _ (e hp)⟩
  · rintro s t ⟨c,a,k⟩ ⟨d,e,l⟩
    exact ⟨max c d,a.trans_le (le_max_left _ _),fun y hy =>
      hy.elim (fun z => (k _ z).trans (le_max_left _ _)) (fun z => (l _ z).trans (le_max_right _ _))⟩
  intro x hx
  obtain ⟨c,e⟩ := b x hx
  exact ⟨{y | f y ≤ c},e.filter_mono nhdsWithin_le_nhds,max c 1,zero_lt_one.trans_le (le_max_right _ _),
    fun _ hy => le_trans hy (le_max_left _ _)⟩

theorem Test.local_bound [∀ u, Subsingleton (D.chart u).G] (v : Test D) (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ‖v.grad y‖ ≤ (‖v.grad p‖+1)*4 := by
  let _ := D.top
  obtain ⟨U,u,b⟩ := square_nhds (strict_lip (v.deriv p))
  dsimp only
  rw [← Chart.center D p,eventually_map]
  filter_upwards [eventually_eventually_nhds.mpr u,Chart.bounds D p] with z k l
  apply (l.2.2.1 _).trans
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply ((v.deriv _).in_chart l.1).hasFDerivAt.le_of_lip' (by positivity)
  filter_upwards [k] with y hy using b y hy z (mem_of_mem_nhds k)

theorem Test.move_norm [∀ u, Subsingleton (D.chart u).G] (a b : Test D) (g : Γ) (r : ∀ x, a.val (g • x) = b.val x) (x : X) :
    ‖a.grad (g • x)‖ = ‖b.grad x‖ := by
  have k := (a.deriv (g • x)).move
  rw [show (fun y => a.val (g • y)) = b.val from funext r] at k
  rw [← k.unique (b.deriv x),Chart.pull_iso]


open scoped Classical
open Finset
namespace Bumps
variable (A : Bumps D) {p x : X}
variable (h : A.Covers Set.univ)

def share (j : A.J) : Test D where
  val x := (A.cut j).val x * (A.sum.val x)⁻¹
  grad x := (A.cut j).val x • ((-(A.sum.val x ^ 2)⁻¹) • A.sum.grad x) +
    (A.sum.val x)⁻¹ • (A.cut j).grad x
  deriv x := ((A.cut j).deriv x).mul
    ((A.sum.deriv x).chain (hasStrictDerivAt_inv (A.sum_pos h x).ne'))

theorem share_zero {j : A.J} (k : j ∉ A.live x) :
    (A.share h j).val x = 0 ∧ (A.share h j).grad x = 0 := by
  simp [share,(A.off k).1,(A.off k).2]

theorem share_move (g : Γ) (j : A.J) (x : X) :
    (A.share h j).val (g • x) = (A.share h (A.right g j)).val x := by
  simp only [share,A.right_val,A.sum_move]

theorem share_sum (x : X) : ∑ j ∈ A.live x, (A.share h j).val x = 1 := by
  simp only [share,← sum_mul]
  exact mul_inv_cancel₀ (A.sum_pos h x).ne'

theorem share_deriv (x : X) : ∑ j ∈ A.live x, (A.share h j).grad x = 0 := by
  let _ := D.top
  let k := A.add (A.share h) (fun _ _ e => (A.share_zero h e).1)
  exact k.off (v := 1) (.of_forall (A.share_sum h))

def grad_sum (x : X) := ∑ j ∈ A.live x, ‖(A.share h j).grad x‖

theorem grad_sum_inv (g : Γ) (x : X) : A.grad_sum h (g • x) = A.grad_sum h x := by
  have := A.plain
  exact A.total_move (fun j y => ‖(A.share h j).grad y‖) g x
    (fun j => Test.move_norm _ _ g (A.share_move h g j) _)

theorem grad_bound : ∃ B > 0, ∀ x, A.grad_sum h x ≤ B := by
  have := A.plain
  let _ := D.top
  obtain ⟨K,c,e⟩ := D.compact
  have n (p) (_ : p ∈ K) : ∃ C, ∀ᶠ y in 𝓝 p, A.grad_sum h y ≤ C := by
    refine ⟨∑ j ∈ A.live p, (‖(A.share h j).grad p‖+1)*4,?_⟩
    have l := A.total_eq (fun j y => ‖(A.share h j).grad y‖)
      (fun y j k => by rw [(A.share_zero h k).2,norm_zero]) p
    filter_upwards [l,(eventually_all_finset (A.live p)).mpr
      (fun j _ => (A.share h j).local_bound p)] with y q z
    exact q.trans_le (sum_le_sum z)
  obtain ⟨B,a,k⟩ := compact_bound c _ n
  refine ⟨B,a,fun x => ?_⟩
  obtain ⟨g,u⟩ := e x
  rw [← A.grad_sum_inv h g x]
  exact k _ u

end Bumps

end Tilt
end SphereIntegrality
end
