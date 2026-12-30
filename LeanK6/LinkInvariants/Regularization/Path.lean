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

public import LeanK6.LinkInvariants.Regularization.Ambient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing Set Function Filter Topology

variable {f g : ℝ → E3}

theorem smooth_linearPath (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (u : unitInterval) :
    ContDiff ℝ 1 (linearPath f g u) :=
  by unfold linearPath blend; fun_prop

theorem deriv_linearPath (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (u : unitInterval) :
    deriv (linearPath f g u) = linearPath (deriv f) (deriv g) u := by
  funext t
  exact ((((hf.differentiable one_ne_zero t).hasDerivAt.const_smul (1 - u.val)).fun_add
    ((hg.differentiable one_ne_zero t).hasDerivAt.const_smul u.val))).deriv

theorem eventually_straight (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hg : Continuous g) (hq : Periodic g 1)
    (hi : ∀ t, LinearIndependent ℝ ![deriv f t, g t]) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E3, NearbyFin f v → NearbyFin g w →
      ∀ ε, Width ε → StraightComparison (deriv f) g (deriv (curve v ε)) (curve w ε) := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : Fin n → E3,
      NearbyFin f v → NearbyFin g w → ∀ ε, Width ε →
      ∀ u a t, LinearIndependent ℝ ![linearPath (deriv f) (deriv (curve v ε)) u t,
        linearPath g (curve w ε) a t] by
    filter_upwards [h] with n hn inst v w hv hw ε he
    exact ⟨continuous_linearPath hf.continuous_deriv_one (curve_smooth _ he).continuous_deriv_one,
      periodic_linearPath (periodic_derivative hp) (periodic_derivative (periodic_curve _ _)),
      continuous_linearPath hg (curve_smooth _ he).continuous,
      periodic_linearPath hq (periodic_curve _ _), hn v w hv hw ε he⟩
  by_contra bad
  obtain ⟨n,hn,hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  simp only [not_forall] at hb
  choose inst v w hv hw e he u a t ht using hb
  have hb' (m : ℕ) :
      ¬ LinearIndependent ℝ ![
        linearPath (deriv f) (deriv (curve (v m) (e m))) (u m) (Int.fract (t m)),
        linearPath g (curve (w m) (e m)) (a m) (Int.fract (t m))] := by
    rw [periodic_fract (periodic_linearPath (periodic_derivative hp)
      (periodic_derivative (periodic_curve _ _)) _), periodic_fract (periodic_linearPath hq
        (periodic_curve _ _) _)]
    exact ht m
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    (x := fun m => Int.fract (t m)) (fun m => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hn' := hn.comp hφ.tendsto_atTop
  let _ : ∀ i, NeZero ((n ∘ φ) i) := fun i => inst (φ i)
  have hl := tendsto_curve_deriv hf hp hn' (fun m => hv (φ m)) (fun m => he (φ m)) hx
  have hr := tendsto_curve hg.continuousAt hq hn' (fun m => hw (φ m)) (fun m => he (φ m)) hx
  have hl' := tendsto_blend ((hf.continuous_deriv_one.tendsto x).comp hx) hl
    (u := fun m => (u (φ m)).val) (Eventually.of_forall fun m => (u (φ m)).property)
  have hr' := tendsto_blend ((hg.tendsto x).comp hx) hr
    (u := fun m => (a (φ m)).val) (Eventually.of_forall fun m => (a (φ m)).property)
  obtain ⟨m, hm⟩ := (transverse_eventually (hi x) hl' hr').exists
  exact hb' (φ m) hm

variable {C : Type*} {L : SphereLink C} {F : SphereFraming L} {S : Stereo} {h : L.Avoids S}
  {n : ℕ} [NeZero n] {v w : C → Fin n → E3} {ε δ : ℝ} {A : AmbientIsotopy S3}

structure RibbonPath (F : SphereFraming L) (S : Stereo) (h : L.Avoids S)
    (v w : C → Fin n → E3) (ε δ : ℝ) (A : AmbientIsotopy S3) : Prop where
  width : Width ε
  radius : 0 < δ
  source : RibbonEmbedded (L.project S h).curve (F.project S h).vector δ
  carries : Carries F S h v w ε δ A
  straight : ∀ i, StraightComparison (deriv ((L.project S h).curve i)) ((F.project S h).vector i)
    (deriv (curve (v i) ε)) (curve (w i) ε)

namespace RibbonPath

variable (p : RibbonPath F S h v w ε δ A)

include p

theorem transverse (u : unitInterval) (i : C) (t : ℝ) :
    LinearIndependent ℝ ![
      deriv (linearPath ((L.project S h).curve i) (curve (v i) ε) u) t,
      linearPath ((F.project S h).vector i) (curve (w i) ε) u t] := by
  rw [deriv_linearPath ((L.project S h).smooth _) (curve_smooth _ p.width)]
  exact (p.straight i).transverse u u t

def core (u : unitInterval) : C1Link C E3 where
  curve i := linearPath ((L.project S h).curve i) (Regularization.curve (v i) ε) u
  periodic i := periodic_linearPath ((L.project S h).periodic i) (periodic_curve _ _) u
  smooth i := smooth_linearPath ((L.project S h).smooth i) (curve_smooth _ p.width) u
  immersed i t := (p.transverse u i t).ne_zero 0
  embedded := (p.carries.ribbon u p.source).embedded p.radius.le

def field (u : unitInterval) : LinkApprox.Framing (p.core u) where
  vector i := linearPath ((F.project S h).vector i) (curve (w i) ε) u
  periodic i := periodic_linearPath ((F.project S h).periodic i) (periodic_curve _ _) u
  smooth i := smooth_linearPath ((F.project S h).smooth i) (curve_smooth _ p.width) u
  transverse i t := p.transverse u i t

theorem ribbon (u : unitInterval) :
    RibbonEmbedded (p.core u).curve (p.field u).vector δ := p.carries.ribbon u p.source

@[simp] theorem core_zero (i : C) : (p.core 0).curve i = (L.project S h).curve i :=
  linearPath_zero _ _

@[simp] theorem core_one (i : C) : (p.core 1).curve i = curve (v i) ε := linearPath_one _ _

@[simp] theorem field_zero (i : C) : (p.field 0).vector i = (F.project S h).vector i :=
  linearPath_zero _ _

@[simp] theorem field_one (i : C) : (p.field 1).vector i = curve (w i) ε := linearPath_one _ _

end RibbonPath

theorem exists_ribbon_path [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    (F : SphereFraming L) (S : Stereo) (h : L.Avoids S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ v w : C → Fin n → E3,
      (∀ i, NearbyFin ((L.project S h).curve i) (v i)) →
      (∀ i, NearbyFin ((F.project S h).vector i) (w i)) →
      ∀ ε, Width ε → EmbeddingPath (track F S h v w ε δ) ∧
        ∃ A : AmbientIsotopy S3, RibbonPath F S h v w ε δ A := by
  obtain ⟨δ,hd,hr,hb⟩ := exists_ambient F S h
  let l := L.project S h
  let g := F.project S h
  have hall := eventually_all.mpr (fun i => eventually_straight
    (l.smooth i) (l.periodic i) (g.smooth i).continuous (g.periodic i) (g.transverse i))
  refine ⟨δ,hd,?_⟩
  filter_upwards [hb,hall] with m hm hs inst v w hv hw ε he
  obtain ⟨hp,A,ha⟩ := hm v w hv hw ε he
  exact ⟨hp,A,he,hd,hr,ha,fun i => hs i _ _ (hv i) (hw i) ε he⟩

end LeanK6.Divisibility.Regularization
