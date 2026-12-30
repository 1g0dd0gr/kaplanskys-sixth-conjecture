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

public import LeanK6.Rigidity.HarmonicForms.Transfer
public import LeanK6.Rigidity.HarmonicForms.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Net

variable {Γ X W V : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : Net Γ X W) (i : N.ι)

theorem rotate_lapl (g : (N.chart i).G) (h : W → V) (hh : ContDiff ℝ ∞ h)
    {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.κ i • lapl (N.a i) (h ∘ (N.chart i).turn g) x =
      N.κ i • lapl (N.a i) h ((N.chart i).turn g x) := by
  let α := (N.chart i).turn g
  have a : ∀ x ∈ ball (0 : W) 4, ContinuousAt (lapl (N.a i) h) x :=
    fun y hy => (smooth_lapl isOpen_ball (N.smooth i) hh.contDiffOn).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hy)
  have b := (smooth_lapl isOpen_ball (N.smooth i)
    (hh.comp α.contDiff).contDiffOn).continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  refine close_eq (f:=fun x => N.κ i • lapl (N.a i) (h ∘ α) x)
    (g:=fun x => N.κ i • lapl (N.a i) h (α x))
    (b.const_smul _) (((a _ (((N.chart i).mem g).mpr hx)).comp α.continuous.continuousAt).const_smul _)
    ?_
  apply (((N.chart i).regular_turn g hx).and_eventually (isOpen_ball.mem_nhds hx)).mono
  rintro y ⟨k,hy⟩
  have my : α y ∈ ball (0 : W) 4 := ((N.chart i).mem g).mpr hy
  obtain ⟨φ,U,oU,yU,sU,p,sφ,m,eq,law⟩ := N.change i i 1 _ my y hy
    (by rw [one_smul]; exact ((N.chart i).fixed g y hy).symm)
  have e : α =ᶠ[𝓝 y] φ := by
    refine k.germ α.continuous.continuousAt (sφ.continuousOn.continuousAt (oU.mem_nhds yU)) p ?_
    filter_upwards [oU.mem_nhds yU] with z hz
    rw [(N.chart i).fixed g z (sU hz)]
    simpa only [one_smul] using eq z hz
  have u := law y yU V h (hh.contDiffAt.of_le (by norm_num))
  rw [p] at u
  exact (congrArg (N.κ i • ·) (lapl_eq (e.fun_comp h))).trans u

theorem total_lapl (h : W → V) (hh : ContDiff ℝ ∞ h)
    {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.κ i • lapl (N.a i) ((N.chart i).total h) x =
      (N.chart i).total (fun y => N.κ i • lapl (N.a i) h y) x := by
  let f := fun g : (N.chart i).G => h ∘ (N.chart i).turn g
  have d (g) : ContDiffAt ℝ 2 (f g) x :=
    ((hh.comp ((N.chart i).turn g).contDiff).contDiffAt).of_le (by norm_num)
  have e (s : Finset (N.chart i).G) :
      lapl (N.a i) (fun y => ∑ g ∈ s, f g y) x = ∑ g ∈ s, lapl (N.a i) (f g) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [lapl,tr₂]
      have : hess (fun _ : W => (0 : V)) x = 0 := by simp [hess]
      rw [this]; simp
    | insert g s no ih =>
      simp only [Finset.sum_insert no]
      rw [lapl_add (d g) (ContDiffAt.sum fun g _ => d g),ih]
  refine (congrArg (N.κ i • ·) (e Finset.univ)).trans ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => N.rotate_lapl i g h hh hx

end Net

namespace Rotations

variable {X W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : W → X} {r : ℝ}
    (R : Rotations ℝ c r)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : W → V} (hf : ContDiff ℝ ∞ f)

include hf

theorem total_smooth : ContDiff ℝ ∞ (R.total f) :=
  ContDiff.sum fun g _ => hf.comp (R.turn g).contDiff

theorem total_below {k : ℕ} {M δ : ℝ} (m : Below k (closedBall 0 δ) f M) :
    Below k (closedBall 0 δ) (R.total f) ((Fintype.card R.G : ℝ)*M) := by
  have l (g : R.G) : Below k (closedBall 0 δ) (f ∘ R.turn g) M := by
    intro j hj x hx
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact m _ hj _ ((R.closed g).mpr hx)
  have e := Below.sum (U:=Set.univ) isOpen_univ (subset_univ _)
    Finset.univ (f:=fun g => f ∘ R.turn g) (M:=fun _ => M)
    (fun g _ => (hf.comp (R.turn g).contDiff).contDiffOn) (fun g _ => l g)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact e

end

variable {V : Type} [AddCommMonoid V]

theorem total_add (f g : W → V) (x : W) :
    R.total (fun z => f z + g z) x = R.total f x + R.total g x :=
  Finset.sum_add_distrib

theorem total_zero {f : W → V} {x : W} {δ : ℝ} (e : ∀ z, z ∉ closedBall (0 : W) δ → f z = 0)
    (hx : x ∉ closedBall (0 : W) δ) : R.total f x = 0 :=
  Finset.sum_eq_zero fun g _ => e _ (fun h => hx ((R.closed g).mp h))

theorem total_nonneg {f : W → ℝ} (h : ∀ x, 0 ≤ f x) (x : W) : 0 ≤ R.total f x :=
  Finset.sum_nonneg fun _ _ => h _

theorem total_le {f : W → ℝ} (h : ∀ x, 0 ≤ f x) (x : W) : f x ≤ R.total f x := by
  have e := Finset.single_le_sum (s:=Finset.univ) (f:=fun g => f (R.turn g x))
    (fun _ _ => h _) (Finset.mem_univ (1 : R.G))
  rw [R.unit] at e
  exact e

theorem total_smul [DistribSMul ℝ V] (u : ℝ) (f : W → V) (x : W) :
    R.total (fun y => u • f y) x = u • R.total f x :=
  Finset.smul_sum.symm

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

