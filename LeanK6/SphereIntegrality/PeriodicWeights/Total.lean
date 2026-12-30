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
public import LeanK6.SphereIntegrality.PeriodicWeights.Bumps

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
open scoped Classical
open Finset
namespace Bumps
variable (A : Bumps D) {p x : X}

section
variable {V : Type} [AddCommMonoid V]

def total (a : A.J → X → V) (x : X) := ∑ j ∈ A.live x, a j x

theorem total_eq (a : A.J → X → V) (k : ∀ x j, j ∉ A.live x → a j x = 0) (p : X) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, A.total a y = ∑ j ∈ A.live p, a j y := by
  let _ := D.top
  filter_upwards [A.live_near p] with y h using Finset.sum_subset h (fun j _ n => k _ _ n)

theorem total_move (a : A.J → X → V) (g : Γ) (x : X)
    (h : ∀ j, a j (g • x) = a (A.right g j) x) : A.total a (g • x) = A.total a x := by
  exact sum_bij' (fun i _ => A.right g i) (fun i _ => (A.right g).symm i)
    (fun i => (A.right_mem _ _ _).mp)
    (fun i e => (A.right_mem _ _ _).mpr (by rwa [Equiv.apply_symm_apply]))
    (fun i _ => (A.right g).symm_apply_apply i)
    (fun i _ => (A.right g).apply_symm_apply i) (fun i _ => h i)

end

def add (a : A.J → Test D) (k : ∀ x j, j ∉ A.live x → (a j).val x = 0) : Test D where
  val := A.total fun j => (a j).val
  grad := A.total fun j => (a j).grad
  deriv x := by
    let _ := D.top
    refine (Deriv.sum (s := A.live x) (a := fun j => (a j).val) (l := fun j => (a j).grad x)
      (fun j _ => (a j).deriv x)).congr ?_
    exact (A.total_eq _ k x).mono fun _ h => h.symm

def sum : Test D := A.add (fun i => (A.cut i).toTest) fun _ _ k => (A.off k).1

theorem sum_move (g : Γ) (x : X) : A.sum.val (g • x) = A.sum.val x :=
  A.total_move (fun j => (A.cut j).val) g x (A.right_val g x)

theorem Covers.active {A : Bumps D} {L : Set X} (e : A.Covers L) (a : x ∈ L) :
    ∃ j ∈ A.live x, (A.cut j).val x = 1 := by
  let _ := D.top
  obtain ⟨j,k⟩ := e x a
  exact ⟨j,by_contra fun h => one_ne_zero (k.self_of_nhds.symm.trans (A.off h).1),k.self_of_nhds⟩

theorem sum_pos (e : A.Covers Set.univ) (x : X) : 0 < A.sum.val x := by
  obtain ⟨j,h,k⟩ := e.active (Set.mem_univ x)
  exact lt_of_lt_of_le (by rw [k]; exact one_pos : 0 < (A.cut j).val x)
    (single_le_sum (f := fun i => (A.cut i).val x) (fun i _ => (A.cut i).nonneg x) h)

def heat (t : ℝ) (j : A.J) : Test D where
  val x := Real.exp (t*(A.cut j).val x)-1
  grad x := Real.exp (t*(A.cut j).val x) • (t • (A.cut j).grad x)
  deriv x := by
    have h := ((((A.cut j).deriv x).scale t).chain (Real.hasStrictDerivAt_exp _)).sub (Deriv.const D x 1)
    rw [sub_zero] at h
    exact h

def energy (t : ℝ) := A.add (A.heat t) (fun x j k => by simp [heat,(A.off k).1])

theorem energy_move (t : ℝ) (g : Γ) (x : X) :
    (A.energy t).val (g • x) = (A.energy t).val x :=
  A.total_move (fun j => (A.heat t j).val) g x (fun j => by simp only [heat,A.right_val])

theorem heat_nn {t : ℝ} (a : 0 < t) (x : X) (j : A.J) : 0 ≤ (A.heat t j).val x :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg a.le ((A.cut j).nonneg x)))

theorem energy_nn {t : ℝ} (a : 0 < t) (x : X) : 0 ≤ (A.energy t).val x :=
  sum_nonneg (fun i _ => A.heat_nn a x i)

theorem energy_total (t : ℝ) (x : X) :
    ∑ j ∈ A.live x, Real.exp (t*(A.cut j).val x) = (A.energy t).val x + (A.live x).card := by
  change _ = ∑ j ∈ A.live x, (Real.exp (t*(A.cut j).val x)-1) + _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_add_cancel]

theorem energy_le {t : ℝ} (a : 0 < t) (x : X) (j : A.J) :
    Real.exp (t*(A.cut j).val x) ≤ 1 + (A.energy t).val x := by
  by_cases k : j ∈ A.live x
  · have w : (A.heat t j).val x ≤ (A.energy t).val x :=
      single_le_sum (f := fun i => (A.heat t i).val x) (fun i _ => A.heat_nn a x i) k
    rw [heat] at w
    dsimp only at w
    linarith
  rw [(A.off k).1,mul_zero,Real.exp_zero]
  exact le_add_of_nonneg_right (A.energy_nn a _)

end Bumps

end Tilt
end SphereIntegrality
end
