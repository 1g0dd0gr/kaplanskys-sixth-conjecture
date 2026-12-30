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

public import LeanK6.Rigidity.HarmonicForms.LocalSum
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

set_option autoImplicit false

/-! §4.1. Averages over the group of functions supported in one chart, and
an invariant partition of unity. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open Topology Filter Module Metric Set
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (N : Net Γ X W)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

open Classical in
/-- Extension by zero of a function in a chart. -/
def ext (i : N.ι) (h : W → V) (p : X) : V :=
  (N.chart i).push h p

variable {N}

theorem ext_at (i : N.ι) (h : W → V) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.ext i h (N.c i x) = (N.chart i).total h x :=
  (N.chart i).push_at h hx

theorem ext_none (i : N.ι) (h : W → V) {p : X} (hp : ∀ x ∈ ball (0 : W) 4, N.c i x ≠ p) :
    N.ext i h p = 0 := (N.chart i).push_none h hp

/-- Smooth functions supported in the ball of radius three. -/
def Bump (h : W → V) : Prop := ContDiff ℝ ∞ h ∧ ∀ x, x ∉ closedBall (0 : W) 3 → h x = 0

theorem Bump.off {h : W → V} (hh : Bump h) {x : W} (hx : x ∉ closedBall (0 : W) 3) :
    h =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using hh.2 y hy

/-- The two cases for a translate of a function supported in a chart. -/
theorem piece {i j : N.ι} {g : Γ} {h : W → V} (hh : Bump h) {y : W} (hy : y ∈ ball (0 : W) 4) :
    (∃ x ∈ closedBall (0 : W) 3, N.c j y = g • N.c i x) ∨
      (fun z => N.ext i h (g⁻¹ • N.c j z)) =ᶠ[𝓝 y] fun _ => 0 := by
  by_cases ex : ∃ x ∈ closedBall (0 : W) 3, N.c j y = g • N.c i x
  · exact Or.inl ex
  right
  push Not at ex
  filter_upwards [N.closed i j g y hy ex] with z hz
  by_cases e : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • N.c j z
  · obtain ⟨x,hx,ex⟩ := e
    rw [← ex,ext_at i h hx]
    exact (N.chart i).total_zero hh.2 (fun h3 => hz x h3 (by rw [ex,smul_inv_smul]))
  · push Not at e
    exact ext_none i h e

theorem ext_translate {i j : N.ι} {g : Γ} {h : W → V} {z x : W} (hx : x ∈ ball (0 : W) 4)
    (e : N.c j z = g • N.c i x) : N.ext i h (g⁻¹ • N.c j z) = (N.chart i).total h x := by
  rw [e,inv_smul_smul,ext_at i h hx]

theorem piece_smooth {i j : N.ι} {g : Γ} {h : W → V} (hh : Bump h) :
    ContDiffOn ℝ ∞ (fun z => N.ext i h (g⁻¹ • N.c j z)) (ball 0 4) := by
  intro y hy
  rcases piece (g := g) (i := i) (j := j) hh hy with ⟨x,hx,e⟩ | z
  · have hx' : x ∈ ball (0 : W) 4 := closedBall_subset_ball (by norm_num) hx
    obtain ⟨φ,U,oU,yU,-,-,sφ,maps,eq,-⟩ := N.change i j g x hx' y hy e
    have s : ContDiffAt ℝ ∞ (fun z => (N.chart i).total h (φ z)) y :=
      ((N.chart i).total_smooth hh.1).contDiffAt.comp y (sφ.contDiffAt (oU.mem_nhds yU))
    refine (s.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [oU.mem_nhds yU] with z hz using ext_translate (maps hz) (eq z hz)
  · exact (contDiffAt_const.congr_of_eventuallyEq z).contDiffWithinAt

/-- The operator on a translate of a function supported in a chart. -/
theorem piece_lapl {i j : N.ι} {g : Γ} {h : W → V} (hh : Bump h) {y : W}
    (hy : y ∈ ball (0 : W) 4) :
    N.κ j • lapl (N.a j) (fun z => N.ext i h (g⁻¹ • N.c j z)) y =
      N.ext i (fun x => N.κ i • lapl (N.a i) h x) (g⁻¹ • N.c j y) := by
  by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c j y = g • N.c i x
  · obtain ⟨x,hx,e⟩ := ex
    obtain ⟨φ,U,oU,yU,-,φy,sφ,maps,eq,law⟩ := N.change i j g x hx y hy e
    rw [ext_translate hx e,← N.total_lapl i h hh.1 hx]
    have l := law y yU V ((N.chart i).total h)
      (((N.chart i).total_smooth hh.1).contDiffAt.of_le (by norm_num))
    rw [φy] at l
    rw [← l]
    refine congrArg (N.κ j • ·) (lapl_eq ?_)
    filter_upwards [oU.mem_nhds yU] with z hz using ext_translate (maps hz) (eq z hz)
  · have z := (piece (g:=g) (i:=i) (j:=j) hh hy).resolve_left
      (fun ⟨x,hx,e⟩ => ex ⟨x,closedBall_subset_ball (by norm_num) hx,e⟩)
    have n : ∀ x ∈ ball (0 : W) 4, N.c i x ≠ g⁻¹ • N.c j y :=
      fun x hx h => ex ⟨x,hx,by rw [h,smul_inv_smul]⟩
    rw [ext_none _ _ n,lapl_eq z,lapl,tr₂]
    have : hess (fun _ : W => (0 : V)) y = 0 := by simp [hess]
    rw [this]; simp

variable (N ρ) in
/-- The average over the group. -/
def av (i : N.ι) (h : W → V) (p : X) : V := ∑ᶠ g : Γ, ρ g (N.ext i h (g⁻¹ • p))

theorem av_support (i : N.ι) (h : W → V) (p : X) :
    (Function.support fun g : Γ => ρ g (N.ext i h (g⁻¹ • p))).Finite := by
  obtain ⟨g',j,y,hy,rfl⟩ := N.cover p
  have hy' : y ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hy
  refine ((N.finite i j).image fun g => g'*g).subset fun g hg => ?_
  by_contra no
  refine hg ?_
  have : N.ext i h (g⁻¹ • g' • N.c j y) = 0 := by
    refine ext_none i h fun x hx e => no ⟨g'⁻¹*g,⟨x,hx,y,hy',?_⟩,mul_inv_cancel_left _ _⟩
    rw [e,← mul_smul,← mul_smul]; simp
  beta_reduce
  rw [this,map_zero]

theorem av_equiv (i : N.ι) (h : W → V) (g : Γ) (p : X) :
    N.av ρ i h (g • p) = ρ g (N.av ρ i h p) := by
  have m : ρ g (∑ᶠ k : Γ, ρ k (N.ext i h (k⁻¹ • p))) =
      ∑ᶠ k : Γ, ρ g (ρ k (N.ext i h (k⁻¹ • p))) :=
    ((ρ g : V →L[ℝ] V).toLinearMap.toAddMonoidHom).map_finsum (av_support i h p)
  rw [av,av,m,← finsum_comp_equiv (Equiv.mulLeft g)]
  refine finsum_congr fun k => ?_
  change ρ (g*k) (N.ext i h ((g*k)⁻¹ • g • p)) = ρ g (ρ k (N.ext i h (k⁻¹ • p)))
  rw [map_mul,mul_inv_rev,mul_smul,inv_smul_smul]; rfl

/-- The average in a chart is a finite sum. -/
theorem av_chart (i j : N.ι) (h : W → V) {y : W} (hy : y ∈ ball (0 : W) 4) :
    N.av ρ i h (N.c j y) =
      ∑ g ∈ (N.finite i j).toFinset, ρ g (N.ext i h (g⁻¹ • N.c j y)) := by
  refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
  rw [Set.Finite.coe_toFinset]
  by_contra no
  refine hg ?_
  have : N.ext i h (g⁻¹ • N.c j y) = 0 :=
    ext_none i h fun x hx e => no ⟨x,hx,y,hy,by rw [e,smul_inv_smul]⟩
  beta_reduce
  rw [this,map_zero]

theorem av_mem {i : N.ι} {h : W → V} (hh : Bump h) : N.av ρ i h ∈ N.sect ρ := by
  refine ⟨fun j => ?_,fun g p => av_equiv i h g p⟩
  have s : ContDiffOn ℝ ∞ (fun y => ∑ g ∈ (N.finite i j).toFinset,
      ρ g (N.ext i h (g⁻¹ • N.c j y))) (ball 0 4) :=
    ContDiffOn.sum fun g _ => (ρ g).contDiff.comp_contDiffOn (piece_smooth hh)
  exact s.congr fun y hy => av_chart i j h hy

theorem bump_lapl {i : N.ι} {h : W → V} (hh : Bump h) :
    Bump (fun x => N.κ i • lapl (N.a i) h x) := by
  have zero : ∀ x, x ∉ closedBall (0 : W) 3 → ∀ᶠ y in 𝓝 x, N.κ i • lapl (N.a i) h y = 0 := by
    intro x hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    rw [lapl_eq (hh.off hy),lapl,tr₂]
    have : hess (fun _ : W => (0 : V)) y = 0 := by simp [hess]
    rw [this]
    simp
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,fun x hx => (zero x hx).self_of_nhds⟩
  by_cases hx : x ∈ closedBall (0 : W) 3
  · exact ((smooth_lapl isOpen_ball (N.smooth i) hh.1.contDiffOn).const_smul _).contDiffAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (zero x hx)

/-- The operator on an average. -/
theorem lap_av {i : N.ι} {h : W → V} (hh : Bump h) :
    N.lap (N.av ρ i h) = N.av ρ i (fun x => N.κ i • lapl (N.a i) h x) := by
  have m₁ := lap_sect (av_mem (ρ := ρ) (i := i) hh)
  have m₂ := av_mem (ρ := ρ) (i := i) (bump_lapl (i := i) hh)
  funext p
  obtain ⟨g₀,j,y,hy,rfl⟩ := N.cover p
  have hy' : y ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hy
  rw [m₁.2,m₂.2]
  congr 1
  rw [lap_chart (av_mem hh) j hy',av_chart i j _ hy']
  have e : (fun z => N.av ρ i h (N.c j z)) =ᶠ[𝓝 y] fun z => ∑ g ∈ (N.finite i j).toFinset,
      ρ g (N.ext i h (g⁻¹ • N.c j z)) := by
    filter_upwards [isOpen_ball.mem_nhds hy'] with z hz using av_chart i j h hz
  rw [lapl_eq e]
  have sum : ∀ s : Finset Γ, lapl (N.a j) (fun z => ∑ g ∈ s, ρ g (N.ext i h (g⁻¹ • N.c j z))) y =
      ∑ g ∈ s, ρ g (lapl (N.a j) (fun z => N.ext i h (g⁻¹ • N.c j z)) y) := by
    intro s
    classical
    have at2 : ∀ g : Γ, ContDiffAt ℝ 2 (fun z => N.ext i h (g⁻¹ • N.c j z)) y := fun g =>
      smooth_at isOpen_ball (piece_smooth hh) hy' 2
    have at2' : ∀ g : Γ, ContDiffAt ℝ 2 (fun z => ρ g (N.ext i h (g⁻¹ • N.c j z))) y := fun g =>
      (ρ g).contDiff.contDiffAt.comp y (at2 g)
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [lapl,tr₂]
      have : hess (fun _ : W => (0 : V)) y = 0 := by simp [hess]
      rw [this]; simp
    | insert g s hg ih =>
      simp only [Finset.sum_insert hg]
      rw [lapl_add (at2' g) (ContDiffAt.sum fun g _ => at2' g),ih,lapl_map (ρ g) (at2 g)]
  rw [sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← map_smul,piece_lapl hh hy']

/-- The seminorms of an average. -/
theorem av_bound (ρ : Γ →* (V →L[ℝ] V)) (i : N.ι) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (h : W → V)
    (hh : Bump h) (M : ℝ), 0 ≤ M → Below k (closedBall 0 3) h M →
      N.nm ρ k ⟨N.av ρ i h,av_mem hh⟩ ≤ C*M := by
  choose t t1 hT using fun (q : N.ι × Γ) => N.transfer i q.1 q.2 k
  let T := fun q => t q * (Fintype.card (N.chart i).G : ℝ)
  have T1 (q) : 1 ≤ T q := one_le_mul_of_one_le_of_one_le (t1 q)
    (by exact_mod_cast (Fintype.card_pos (α:=(N.chart i).G)))
  have term : ∀ j, ∀ g ∈ (N.finite i j).toFinset, 0 ≤ ‖ρ g‖*T (j,g) := fun j g _ =>
    mul_nonneg (norm_nonneg _) (zero_le_one.trans (T1 _))
  have S0 : ∀ j, 0 ≤ ∑ g ∈ (N.finite i j).toFinset, ‖ρ g‖*T (j,g) := fun j =>
    Finset.sum_nonneg (term j)
  refine ⟨∑ j, ∑ g ∈ (N.finite i j).toFinset, ‖ρ g‖*T (j,g),
    Finset.sum_nonneg fun j _ => S0 j,fun h hh M M0 hM => ?_⟩
  refine nm_le (mul_nonneg (Finset.sum_nonneg fun j _ => S0 j) M0) fun j => ?_
  have each : ∀ g : Γ, Below k (closedBall 0 2) (fun y => N.ext i h (g⁻¹ • N.c j y))
      (T (j,g)*M) := by
    intro g m hm y hy
    have y4 := two_sub hy
    have T0 := zero_le_one.trans (T1 (j,g))
    rcases piece (g := g) (i := i) (j := j) hh y4 with ⟨x,hx,e⟩ | z
    · unfold T
      rw [mul_assoc]
      exact hT (j,g) y (closedBall_subset_closedBall (by norm_num) hy) x hx e V
        ((N.chart i).total h) _ ((N.chart i).total_smooth hh.1).contDiffOn
        (Eventually.of_forall fun z x' hx' e' => ext_translate hx' e') _
        (((N.chart i).total_below hh.1 hM).mono le_rfl (singleton_subset_iff.mpr hx) le_rfl)
        m hm y rfl
    · rw [(z.iteratedFDeriv ℝ m).self_of_nhds]
      simpa using mul_nonneg T0 M0
  have s := Below.sum isOpen_ball two_sub (N.finite i j).toFinset
    (fun g _ => (ρ g).contDiff.comp_contDiffOn (piece_smooth (g := g) (i := i) (j := j) hh))
    fun g _ => (each g).map isOpen_ball two_sub (ρ g) (piece_smooth hh)
  refine (s.congr isOpen_ball two_sub fun y hy => av_chart i j h hy).mono le_rfl subset_rfl ?_
  have e : ∑ g ∈ (N.finite i j).toFinset, ‖ρ g‖*(T (j,g)*M) =
      (∑ g ∈ (N.finite i j).toFinset, ‖ρ g‖*T (j,g))*M := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => S0 j) (Finset.mem_univ j)) M0

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net
end
