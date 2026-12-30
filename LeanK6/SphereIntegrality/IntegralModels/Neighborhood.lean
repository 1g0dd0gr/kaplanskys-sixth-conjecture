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
public import LeanK6.SphereIntegrality.IntegralModels.Atlas
public import LeanK6.Rigidity.HarmonicForms.MetricAtlas
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400


open Metric LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff NNReal
attribute [local instance] InnerProductSpace.complexToReal

namespace Germ
variable {Γ X M : Type} [Group Γ] [MulAction Γ X] [Group M]
    (D : ClosedHermitianForm Γ X) {E : ℕ → Estimate X M} {A : Motion Γ X M}

theorem transition {r : X → ℝ} (sub : ∀ x, r x ≤ D.r x)
    (x y : X) (g : Γ) (h : g • y ∈ D.c x '' ball (0 : D.E) (r x)) :
    ∃ (φ : D.E → D.E) (N : Set D.E) (C : ℝ≥0), N ∈ 𝓝 (0:D.E) ∧ LipschitzOnWith C φ N ∧
      MapsTo φ N (ball 0 (r x)) ∧ ∀ t ∈ N, D.c x (φ t) = g • D.c y t := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨φ,U,o,m,_,zero,smooth,_,eq,_⟩ := D.change x y g⁻¹ p
    (ball_subset_ball (sub x) hp) 0 (mem_ball_self (D.pos y)) (by rw [D.centre,e,inv_smul_smul])
  have hφ := smooth.contDiffAt (o.mem_nhds m)
  obtain ⟨C,N,n,lip⟩ := (hφ.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  have nb := hφ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (zero.symm ▸ hp :
    φ 0 ∈ ball 0 (r x)))
  refine ⟨φ,N ∩ U ∩ φ ⁻¹' ball 0 (r x),C,inter_mem (inter_mem n (o.mem_nhds m)) nb,
    lip.mono (fun _ h => h.1.1),fun _ h => h.2,fun t ht => ?_⟩
  rw [eq _ ht.1.2,smul_inv_smul]

theorem atlas_of_charts [∀ p, Subsingleton (D.chart p).G] {r : X → ℝ} (pos : ∀ x, 0 < r x) (sub : ∀ x, r x ≤ D.r x) :
    letI := D.top
    ∀ F : ∀ i : ℕ, Germ (E i) (-↑i),
    (∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ ball (0 : D.E) (r x), ∀ᶠ w in 𝓝 z,
      (E i).bd (D.c x z) (D.c x w) (C * dist w z) ((F i).F (D.c x z) (D.c x w))) →
    (∀ g i, (F i).Symmetry (g • ·) (fun x => A.val g x i)) →
    Atlas F D.c (fun x => ball (0:D.E) (r x)) A := by
  let _ := D.top
  intro F h sym
  refine ⟨fun x => ?_,fun x => mem_ball_self (pos x),D.centre,?_,transition D sub,sym⟩
  · obtain ⟨C,hc,est⟩ := h x
    exact ⟨(D.inj x).mono (ball_subset_ball (sub x)),C,
      fun i => ⟨(D.cont x).mono (ball_subset_ball (sub x)),convex_ball _ _,hc,
        fun z hz => (est i z hz).filter_mono nhdsWithin_le_nhds⟩⟩
  · intro x U hu
    obtain ⟨V,v,o,m⟩ := _root_.mem_nhds_iff.mp hu
    have n := D.image x (ball 0 (r x) ∩ V)
      (fun _ h => ball_subset_ball (sub x) h.1) (isOpen_ball.inter o)
    exact mem_of_superset (n.mem_nhds ⟨0,⟨mem_ball_self (pos x),m⟩,D.centre x⟩)
      (image_mono (inter_subset_inter_right _ v))

structure Approximate [TopologicalSpace X] (E : ℕ → Estimate X M) (A : Motion Γ X M) where
  T : X → X → ℕ → M
  bound : ∀ x, ∀ᶠ y in 𝓝 x, Uniform E x y (T x y)
  law : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, Close E x z (T x y * T y z) (T x z)
  equiv : ∀ g x, ∀ᶠ y in 𝓝 x, Close E (g • x) (g • y) (T (g • x) (g • y))
    (fun i => A.val g x i * T x y i * (A.val g y i)⁻¹)

theorem approximate [∀ p, Subsingleton (D.chart p).G] {r : X → ℝ} (pos : ∀ x, 0 < r x) (sub : ∀ x, r x ≤ D.r x) :
    letI := D.top
    ∀ F : ∀ i : ℕ, Germ (E i) (-↑i),
    (∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ ball (0 : D.E) (r x), ∀ᶠ w in 𝓝 z,
      (E i).bd (D.c x z) (D.c x w) (C * dist w z) ((F i).F (D.c x z) (D.c x w))) →
    (∀ g i, (F i).Symmetry (g • ·) (fun x => A.val g x i)) →
    Nonempty (Approximate E A) := by
  let _ := D.top
  intro F h sym
  have a := atlas_of_charts D pos sub F h sym
  obtain ⟨T,t⟩ := a.select
  refine ⟨T,fun x => ?_,a.law t,fun g x => a.equiv t g x (D.smul_cont g)⟩
  filter_upwards [a.image x] with y hy using (a.inside t hy).bound

end Germ
end SphereIntegrality
end
