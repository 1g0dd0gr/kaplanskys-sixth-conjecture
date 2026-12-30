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

public import LeanK6.LinkInvariants.LinkGeometry.Secants

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

open Ambient

variable [TopologicalSpace I] {N : I → C1Link C E3} {i : I} {X Y : J → ℝ} {P : J → I}

def Control (L M : C1Link C E3) (ε : ℝ) (c d : C) (s t : ℝ) : Prop :=
  dist (M.curve c s - L.curve c s) (M.curve d t - L.curve d t) ≤
    ε * dist (L.curve c s) (L.curve d t)

theorem Vary.control_pair (h : Vary N) (c d : C) (p : Tendsto P k (𝓝 i))
    (x : Tendsto X k (𝓝 s)) (y : Tendsto Y k (𝓝 t)) (e : 0 < ε) :
    ∀ᶠ j in k, Control (N i) (N (P j)) ε c d (X j) (Y j) := by
  by_cases r : (N i).curve c s = (N i).curve d t
  · obtain ⟨rfl,b,rfl⟩ := (N i).embedded _ _ _ _ r
    filter_upwards [h.local_bound c p x (y.add_const (b:ℝ)) e] with j z
    simp only [periodic_add_int ((N i).periodic c),periodic_add_int ((N (P j)).periodic c)] at z
    exact z
  have v := (((N i).smooth c).continuous.tendsto _).comp x
  have w := (((N i).smooth d).continuous.tendsto _).comp y
  have f := ((h.point c).tendsto (i,s)).comp (p.prodMk_nhds x)
  have g := ((h.point d).tendsto (i,t)).comp (p.prodMk_nhds y)
  exact (((f.sub v).dist (g.sub w)).eventually_lt ((v.dist w).const_mul ε)
    (by simp only [sub_self,dist_self];exact mul_pos e (dist_pos.mpr r))).mono (fun _ u => u.le)

variable [Finite C]

theorem Vary.control (h : Vary N) (i : I) (e : 0 < ε) :
    ∀ᶠ j in 𝓝 i, RelativeBound ε (onCircles (N i).curve) (onCircles (N j).curve) := by
  have u : ∀ᶠ j in 𝓝 i, ∀ c d, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      Control (N i) (N j) ε c d p.1 p.2 := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
    apply compact_uniform (isCompact_Icc.prod isCompact_Icc)
    intro p _
    exact h.control_pair c d tendsto_fst ((continuous_fst.tendsto p).comp tendsto_snd)
      ((continuous_snd.tendsto p).comp tendsto_snd) e
  filter_upwards [u] with j r
  rintro ⟨c,s⟩ ⟨d,t⟩
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective t
  have b (s : ℝ) : Int.fract s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have a := r c d (Int.fract s,Int.fract t) ⟨b s,b t⟩
  simp only [Control,periodic_fract ((N i).periodic _),periodic_fract ((N j).periodic _)] at a
  simp only [onCircles_coe (N i).periodic,onCircles_coe (N j).periodic]
  exact a

def Short (L M : C1Link C E3) : Prop :=
  ∃ D : Shift E3, ∀ c t, D.displacement (L.curve c t) = M.curve c t - L.curve c t

theorem Vary.short (h : Vary N) (i : I) : ∀ᶠ j in 𝓝 i, Short (N i) (N j) := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have p (i : I) := continuous_onCircles (N i).periodic (fun c => ((N i).smooth c).continuous)
  filter_upwards [h.control i (threshold_pos E3)] with j q
  obtain ⟨D,b⟩ := extend_drift (p i) (p j) ((N i).embedded.injective (N i).periodic) q
  refine ⟨D,fun c t => ?_⟩
  simpa only [onCircles_coe (N i).periodic,onCircles_coe (N j).periodic] using
    b (c,(t : AddCircle (1:ℝ)))

end LeanK6.Divisibility.Geometry
end

