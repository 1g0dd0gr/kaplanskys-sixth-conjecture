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

public import LeanK6.Rigidity.HarmonicForms.Semilinear
public import LeanK6.Rigidity.HarmonicForms.Cross
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false

/-! §4.1. A solution of a semilinear equation whose linearization is
invertible persists for nearby parameters, by successive approximation in
the norm of the first derivatives with bounds in all orders. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net.Semi
open Topology Filter Module Metric Set
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ →* (V →L[ℝ] V)} {S : N.Semi σ}

/-- Uniform continuity on a compact set. -/
theorem uniform_on {Z Z' : Type} [PseudoMetricSpace Z] [NormedAddCommGroup Z'] {f : Z → Z'}
    {A : Set Z} (cA : IsCompact A) (c : ContinuousOn f A) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ y ∈ A, ∀ y' ∈ A, dist y y' < δ → ‖f y-f y'‖ < η := by
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (cA.uniformContinuousOn_of_continuous c) η hη
  exact ⟨δ,δ0,fun y hy y' hy' d => by rw [← dist_eq_norm]; exact hδ y hy y' hy' d⟩

theorem below_pair {W V V' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {U B : Set W} (oU : IsOpen U) (hU : B ⊆ U) {f : W → V} {g : W → V'} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {n : ℕ} {M M' : ℝ} (h : Below n B f M) (h' : Below n B g M') :
    Below n B (fun x => (f x,g x)) (M+M') := by
  have n₁ := ContinuousLinearMap.norm_inl_le_one ℝ V V'
  have n₂ := ContinuousLinearMap.norm_inr_le_one ℝ V V'
  have s := (h.map oU hU (ContinuousLinearMap.inl ℝ V V') hf).add oU hU
    ((ContinuousLinearMap.inl ℝ V V').contDiff.comp_contDiffOn hf)
    ((ContinuousLinearMap.inr ℝ V V').contDiff.comp_contDiffOn hg)
    (h'.map oU hU (ContinuousLinearMap.inr ℝ V V') hg)
  intro j hj x hx
  have M0 := h.nonneg hx
  have M0' := h'.nonneg hx
  have e : (fun x => (f x,g x)) = fun x => ContinuousLinearMap.inl ℝ V V' (f x)+
      ContinuousLinearMap.inr ℝ V V' (g x) := by
    funext x
    change _ = (f x,(0 : V'))+((0 : V),g x)
    simp
  rw [e]
  refine (s j hj x hx).trans ?_
  have := mul_le_mul_of_nonneg_right n₁ M0
  have := mul_le_mul_of_nonneg_right n₂ M0'
  linarith

/-- Values near those of a given function. -/
theorem exists_range [FiniteDimensional ℝ V] {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) :
    ∃ r 𝒦, 0 < r ∧ S.Range 𝒦 ∧ ∀ i, ∀ x ∈ closedBall (0 : W) 2,
      closedBall (N.jet u.1 i x) r ⊆ 𝒦 := by
  set 𝒦₀ := ⋃ i, N.jet u.1 i '' closedBall 0 2 with h𝒦
  have c₀ : IsCompact 𝒦₀ := isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : W) 2).image_of_continuousOn ((jet_smooth u i).continuousOn.mono two_sub)
  have s₀ : 𝒦₀ ⊆ S.O ×ˢ univ := fun z hz => by
    obtain ⟨i,x,-,rfl⟩ := mem_iUnion.mp hz
    exact ⟨hu _,mem_univ _⟩
  obtain ⟨r,r0,hr⟩ := c₀.exists_cthickening_subset_open (S.isOpen.prod isOpen_univ) s₀
  exact ⟨r,cthickening r 𝒦₀,r0,⟨c₀.cthickening,hr⟩,fun i x hx =>
    closedBall_subset_cthickening (show N.jet u.1 i x ∈ 𝒦₀ from
      mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩) r⟩

section Near
variable {u : N.sect σ} {r₀ : ℝ} {𝒦 : Set (V × (W →L[ℝ] V))} (hr : 0 < r₀) (h : S.Range 𝒦)
  (sub : ∀ i, ∀ x ∈ closedBall (0 : W) 2, closedBall (N.jet u.1 i x) r₀ ⊆ 𝒦)
include sub

theorem near_within {w : N.sect σ} (hw : N.nm σ 1 w ≤ r₀) : Within 𝒦 (u+w) := fun i x hx => by
  refine sub i x hx ?_
  rw [jet_add _ _ i (two_sub hx),mem_closedBall_iff_norm,add_sub_cancel_left]
  exact (jet_le w i hx).trans hw

end Near

section Lin
variable [FiniteDimensional ℝ V]

/-- The values stay in the domain for a small change. -/
theorem near_dom {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ p, (u+s • v).1 p ∈ S.O := by
  obtain ⟨r,𝒦,hr,h,sub⟩ := exists_range hu
  have c : Continuous fun s : ℝ => |s| * N.nm σ 1 v := by fun_prop
  have l := c.tendsto 0
  rw [abs_zero,zero_mul] at l
  refine (l.eventually (gt_mem_nhds hr)).mono fun s hs => h.mem (near_within sub ?_)
  rw [map_smul_eq_mul]; exact hs.le

/-- The derivative of the expression along a line. -/
theorem along (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) : HasDerivAt (fun s : ℝ => (S.val t (u+s • v)).1 (N.c i x))
      (fderiv ℝ (S.F i) (t,x,N.jet u.1 i x) (0,0,N.jet v.1 i x)) 0 := by
  have e : (fun s : ℝ => (S.val t (u+s • v)).1 (N.c i x)) =ᶠ[𝓝 0]
      fun s => S.F i (t,x,N.jet u.1 i x+s • N.jet v.1 i x) := by
    filter_upwards [near_dom hu v] with s hs
    rw [S.chart t _ hs i x hx,jet_add _ _ i hx,jet_smul _ _ i hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have d₁ : HasFDerivAt (S.F i) (fderiv ℝ (S.F i) (t,x,N.jet u.1 i x)) (t,x,N.jet u.1 i x) :=
    (((S.smooth i).contDiffAt (S.dom_open.mem_nhds
      ⟨mem_univ _,hx,hu _,mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasDerivAt (fun s : ℝ => (t,x,N.jet u.1 i x+s • N.jet v.1 i x))
      ((0 : ℝ),(0 : W),N.jet v.1 i x) 0 := by
    have d := ((hasDerivAt_id (0 : ℝ)).smul_const (N.jet v.1 i x)).const_add (N.jet u.1 i x)
    rw [one_smul] at d
    exact HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _) d)
  exact d₁.comp_hasDerivAt_of_eq (0 : ℝ) d₂ (by simp)

variable (S) in
/-- The derivative of the expression in the direction of a function. -/
def slope (t : ℝ) (u v : N.sect σ) (p : X) : V := deriv (fun s : ℝ => (S.val t (u+s • v)).1 p) 0

theorem slope_chart (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) : S.slope t u v (N.c i x) =
      fderiv ℝ (S.F i) (t,x,N.jet u.1 i x) (0,0,N.jet v.1 i x) := (along t hu v i hx).deriv

theorem slope_act (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) (g : Γ) (p : X) :
    S.slope t u v (g • p) = σ g (S.slope t u v p) := by
  have key : ∀ (g : Γ) (i : N.ι), ∀ x ∈ ball (0 : W) 4,
      S.slope t u v (g • N.c i x) = σ g (S.slope t u v (N.c i x)) := fun g i x hx => by
    have d := (σ g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (along t hu v i hx)
    rw [slope_chart t hu v i hx]
    refine Eq.trans (congrArg (fun f => deriv f 0) (funext fun s => ?_)) d.deriv
    exact (S.val t (u+s • v)).2.2 g _
  obtain ⟨h,i,x,hx,rfl⟩ := N.cover p
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  rw [← mul_smul,key _ i x hx',key _ i x hx',map_mul]; rfl

theorem slope_smooth (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (i : N.ι) :
    ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (S.F i) (t,x,N.jet u.1 i x)).comp
      ((ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp
        (ContinuousLinearMap.inr ℝ W (V × (W →L[ℝ] V))))) (ball 0 4) := by
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ (S.F i)) S.dom :=
    (S.smooth i).fderiv_of_isOpen S.dom_open (by norm_num)
  have h₂ := h₁.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk (jet_smooth u i)) :
    ContDiffOn ℝ ∞ (fun x => (t,x,N.jet u.1 i x)) (ball 0 4))
    fun _ hx => ⟨mem_univ _,hx,hu _,mem_univ _⟩
  exact h₂.clm_comp contDiffOn_const

theorem slope_mem (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) :
    S.slope t u v ∈ N.sect σ :=
  ⟨fun i => ((slope_smooth t hu i).clm_apply (jet_smooth v i)).congr fun _ hx =>
    slope_chart t hu v i hx,slope_act t hu v⟩

theorem slope_ext {f g : N.sect σ}
    (h : ∀ i, ∀ x ∈ ball (0 : W) 4, f.1 (N.c i x) = g.1 (N.c i x)) : f = g :=
  Subtype.ext (funext fun p => by
    obtain ⟨h',i,x,hx,rfl⟩ := N.cover p
    rw [f.2.2,g.2.2,h i x (ball_subset_ball (by norm_num) hx)])

variable (S) in
open Classical in
/-- The linearized expression. -/
def lin (t : ℝ) (u : N.sect σ) : N.sect σ →ₗ[ℝ] N.sect σ :=
  if hu : ∀ p, u.1 p ∈ S.O then
    { toFun := fun v => ⟨S.slope t u v,slope_mem t hu v⟩
      map_add' := fun v w => slope_ext fun i x hx => by
        change S.slope t u (v+w) _ = S.slope t u v _+S.slope t u w _
        rw [slope_chart t hu _ i hx,slope_chart t hu _ i hx,slope_chart t hu _ i hx,
          jet_add _ _ i hx,← map_add]
        simp
      map_smul' := fun r v => slope_ext fun i x hx => by
        change S.slope t u (r • v) _ = r • S.slope t u v _
        rw [slope_chart t hu _ i hx,slope_chart t hu _ i hx,jet_smul _ _ i hx,← map_smul]
        simp }
  else 0

theorem lin_chart (t : ℝ) (u : N.sect σ) (hu : ∀ p, u.1 p ∈ S.O) (v : N.sect σ) (i : N.ι) (x : W)
    (hx : x ∈ ball (0 : W) 4) : (S.lin t u v).1 (N.c i x) =
      fderiv ℝ (S.F i) (t,x,N.jet u.1 i x) (0,0,N.jet v.1 i x) := by
  rw [lin,dite_eq_left hu]; exact slope_chart t hu v i hx

/-- The linearized expression has order at most one. -/
theorem lin_low (t : ℝ) {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) : Low (S.lin t u) := by
  intro k
  let ι : V × (W →L[ℝ] V) →L[ℝ] ℝ × W × V × (W →L[ℝ] V) :=
    (ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp (ContinuousLinearMap.inr ℝ W _)
  have sm : ∀ i, ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (S.F i) (t,x,N.jet u.1 i x)).comp ι)
      (ball 0 4) := fun i => by
    have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ (S.F i)) S.dom :=
      (S.smooth i).fderiv_of_isOpen S.dom_open (by norm_num)
    have h₂ := h₁.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk (jet_smooth u i)) :
      ContDiffOn ℝ ∞ (fun x => (t,x,N.jet u.1 i x)) (ball 0 4))
      fun x hx => ⟨mem_univ _,hx,hu _,mem_univ _⟩
    exact h₂.clm_comp contDiffOn_const
  choose M M1 hM using fun i => exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub
    (sm i) k
  have M0 := fun i => zero_le_one.trans (M1 i)
  refine ⟨∑ i, 2^k*M i*2,Finset.sum_nonneg fun i _ => by have := M0 i; positivity,fun v => ?_⟩
  have Q0 : 0 ≤ N.nm σ (k+1) v := apply_nonneg _ _
  refine nm_le (mul_nonneg (Finset.sum_nonneg fun i _ => by have := M0 i; positivity) Q0)
    fun i => ?_
  have b : Below k (closedBall 0 2) (N.jet v.1 i) (N.nm σ (k+1) v+N.nm σ (k+1) v) :=
    below_pair isOpen_ball two_sub (v.2.1 i) ((v.2.1 i).fderiv_of_isOpen isOpen_ball (by norm_num))
      ((nm_spec v (k+1) i).mono (Nat.le_succ k) subset_rfl le_rfl)
      (below_succ.mp (nm_spec v (k+1) i)).2
  have e := below_eval isOpen_ball two_sub (sm i) (jet_smooth v i) (hM i) b
  refine (e.congr isOpen_ball two_sub fun x hx => lin_chart t u hu v i x hx).mono le_rfl
    subset_rfl ?_
  have c₁ : 2^k*M i*2 ≤ ∑ i, 2^k*M i*2 := Finset.single_le_sum (f := fun i => 2^k*M i*2)
    (fun i _ => by have := M0 i; positivity) (Finset.mem_univ i)
  calc _ = 2^k*M i*2*N.nm σ (k+1) v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c₁ Q0
end Lin

section Near
variable [FiniteDimensional ℝ V] {u : N.sect σ} {r₀ : ℝ} {𝒦 : Set (V × (W →L[ℝ] V))}
  (hr : 0 < r₀) (h : S.Range 𝒦)
  (sub : ∀ i, ∀ x ∈ closedBall (0 : W) 2, closedBall (N.jet u.1 i x) r₀ ⊆ 𝒦)
include sub hr h

/-- The expression is close to its linearization. -/
theorem near_lin {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-t₀| ≤ r → ∀ k k' : N.sect σ, N.nm σ 1 k ≤ r →
      N.nm σ 1 k' ≤ r → N.nm σ 0 (S.val t (u+k)-S.val t (u+k')-S.lin t₀ u (k-k')) ≤
        η*N.nm σ 1 (k-k') := by
  let ι : V × (W →L[ℝ] V) →L[ℝ] ℝ × W × V × (W →L[ℝ] V) :=
    (ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp (ContinuousLinearMap.inr ℝ W _)
  have nι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun z => by
    change ‖((0 : ℝ),(0 : W),z)‖ ≤ _
    simp [Prod.norm_def]
  have each : ∀ i, ∃ δ, 0 < δ ∧ ∀ y ∈ args 𝒦, ∀ y' ∈ args 𝒦, dist y y' < δ →
      ‖fderiv ℝ (S.F i) y-fderiv ℝ (S.F i) y'‖ < η := fun i =>
    uniform_on h.args_compact (((S.smooth i).fderiv_of_isOpen (m := ∞) S.dom_open
      (by norm_num)).continuousOn.mono h.args_sub) hη
  choose δ δ0 hδ using each
  obtain ⟨r,r0,rle,rδ⟩ : ∃ r, 0 < r ∧ r ≤ r₀ ∧ ∀ i, r < δ i := by
    rcases isEmpty_or_nonempty N.ι with em | ne
    · exact ⟨r₀,hr,le_rfl,fun i => isEmptyElim i⟩
    · obtain ⟨j,-,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      refine ⟨min r₀ (δ j/2),lt_min hr (half_pos (δ0 j)),min_le_left _ _,fun i => ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) ((half_lt_self (δ0 j)).trans_le (hj i (Finset.mem_univ i)))
  refine ⟨r,r0,rle,fun t ht tt k k' hk hk' => ?_⟩
  have uO : ∀ p, u.1 p ∈ S.O := by
    have : Within 𝒦 u := fun i x hx => sub i x hx (mem_closedBall_self hr.le)
    exact h.mem this
  have K0 : 0 ≤ N.nm σ 1 (k-k') := apply_nonneg _ _
  refine nm_le (mul_nonneg hη.le K0) fun i => below_zero.mpr fun x hx => ?_
  set z := N.jet u.1 i x with hz
  have mem : ∀ ζ ∈ closedBall (0 : V × (W →L[ℝ] V)) r, (t,x,z+ζ) ∈ args 𝒦 := fun ζ hζ =>
    ⟨ht,hx,sub i x hx (by
      rw [mem_closedBall_iff_norm,add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hζ).trans rle)⟩
  have mem₀ : (t₀,x,z) ∈ args 𝒦 := ⟨ht₀,hx,sub i x hx (mem_closedBall_self hr.le)⟩
  set A := (fderiv ℝ (S.F i) (t₀,x,z)).comp ι with hA
  have dg : ∀ ζ ∈ closedBall (0 : V × (W →L[ℝ] V)) r, HasFDerivWithinAt
      (fun ζ => S.F i (t,x,z+ζ)-A ζ) ((fderiv ℝ (S.F i) (t,x,z+ζ)).comp ι-A) (closedBall 0 r) ζ := by
    intro ζ hζ
    have d₁ : HasFDerivAt (S.F i) (fderiv ℝ (S.F i) (t,x,z+ζ)) (t,x,z+ζ) :=
      (((S.smooth i).contDiffAt (S.dom_open.mem_nhds (h.args_sub (mem ζ hζ)))).differentiableAt
        (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt (fun ζ : V × (W →L[ℝ] V) => (t,x,z+ζ)) ι ζ := by
      have : HasFDerivAt (fun ζ : V × (W →L[ℝ] V) => (t,x,z)+ι ζ) ι ζ := ι.hasFDerivAt.const_add _
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
      change (t,x,z+ζ) = (t,x,z)+((0 : ℝ),(0 : W),ζ)
      simp
    exact ((d₁.comp ζ d₂).sub A.hasFDerivAt).hasFDerivWithinAt
  have bd : ∀ ζ ∈ closedBall (0 : V × (W →L[ℝ] V)) r,
      ‖(fderiv ℝ (S.F i) (t,x,z+ζ)).comp ι-A‖ ≤ η := by
    intro ζ hζ
    have e : (fderiv ℝ (S.F i) (t,x,z+ζ)).comp ι-A =
        (fderiv ℝ (S.F i) (t,x,z+ζ)-fderiv ℝ (S.F i) (t₀,x,z)).comp ι := by
      rw [hA,ContinuousLinearMap.sub_comp]
    have d : dist (t,x,z+ζ) (t₀,x,z) < δ i := by
      refine lt_of_le_of_lt ?_ (rδ i)
      rw [Prod.dist_eq,Prod.dist_eq]
      refine max_le tt (max_le (by simp [r0.le]) ?_)
      rw [dist_eq_norm]
      change ‖z+ζ-z‖ ≤ r
      rw [add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hζ
    have q := hδ i _ (mem ζ hζ) _ mem₀ d
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ η*1 := mul_le_mul q.le nι ι.opNorm_nonneg hη.le
      _ = η := mul_one _
  have m₁ : N.jet k.1 i x ∈ closedBall (0 : V × (W →L[ℝ] V)) r :=
    mem_closedBall_zero_iff.mpr ((jet_le k i hx).trans hk)
  have m₂ : N.jet k'.1 i x ∈ closedBall (0 : V × (W →L[ℝ] V)) r :=
    mem_closedBall_zero_iff.mpr ((jet_le k' i hx).trans hk')
  have main := (convex_closedBall (0 : V × (W →L[ℝ] V)) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    dg bd m₂ m₁
  have w₁ := h.mem (near_within sub (hk.trans rle))
  have w₂ := h.mem (near_within sub (hk'.trans rle))
  have e : (S.val t (u+k)-S.val t (u+k')-S.lin t₀ u (k-k')).1 (N.c i x) =
      (S.F i (t,x,z+N.jet k.1 i x)-A (N.jet k.1 i x))-
        (S.F i (t,x,z+N.jet k'.1 i x)-A (N.jet k'.1 i x)) := by
    change (S.val t (u+k)).1 (N.c i x)-(S.val t (u+k')).1 (N.c i x)-
      (S.lin t₀ u (k-k')).1 (N.c i x) = _
    rw [S.chart t _ w₁ i x (two_sub hx),S.chart t _ w₂ i x (two_sub hx),
      lin_chart t₀ u uO _ i x (two_sub hx),jet_add _ _ i (two_sub hx),jet_add _ _ i (two_sub hx),
      jet_sub _ _ i (two_sub hx)]
    have : fderiv ℝ (S.F i) (t₀,x,N.jet u.1 i x) (0,0,N.jet k.1 i x-N.jet k'.1 i x) =
        A (N.jet k.1 i x)-A (N.jet k'.1 i x) := by
      rw [← map_sub]; rfl
    rw [this]; abel
  rw [e]
  refine main.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
  rw [← jet_sub _ _ i (two_sub hx)]; exact jet_le _ i hx

/-- The expression is continuous in the parameter. -/
theorem near_par {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-t₀| ≤ δ → N.nm σ 0 (S.val t u-S.val t₀ u) ≤ η := by
  have each : ∀ i, ∃ δ, 0 < δ ∧ ∀ y ∈ args 𝒦, ∀ y' ∈ args 𝒦, dist y y' < δ →
      ‖S.F i y-S.F i y'‖ < η := fun i =>
    uniform_on h.args_compact ((S.smooth i).continuousOn.mono h.args_sub) hη
  choose δ δ0 hδ using each
  obtain ⟨r,r0,rδ⟩ : ∃ r, 0 < r ∧ ∀ i, r < δ i := by
    rcases isEmpty_or_nonempty N.ι with em | ne
    · exact ⟨1,one_pos,fun i => isEmptyElim i⟩
    · obtain ⟨j,-,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ j/2,half_pos (δ0 j),fun i => (half_lt_self (δ0 j)).trans_le (hj i (Finset.mem_univ i))⟩
  have uW : Within 𝒦 u := fun i x hx => sub i x hx (mem_closedBall_self hr.le)
  refine ⟨r,r0,fun t ht tt => nm_le hη.le fun i => below_zero.mpr fun x hx => ?_⟩
  change ‖(S.val t u).1 (N.c i x)-(S.val t₀ u).1 (N.c i x)‖ ≤ η
  rw [S.chart t u (h.mem uW) i x (two_sub hx),S.chart t₀ u (h.mem uW) i x (two_sub hx)]
  refine (hδ i _ ⟨ht,hx,uW i x hx⟩ _ ⟨ht₀,hx,uW i x hx⟩ ?_).le
  refine lt_of_le_of_lt ?_ (rδ i)
  rw [Prod.dist_eq]
  exact max_le tt (by simp [r0.le])
end Near

/-- A solution persists for nearby parameters. -/
theorem step [FiniteDimensional ℝ V] (R : N.Resolvent σ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {u : N.sect σ} (hu : ∀ p, u.1 p ∈ S.O) (eq : N.Lap σ u = S.val t₀ u) {c : ℝ}
    (hc : ∀ s, 0 ≤ s → ∀ v, N.nm σ 0 v ≤
      c*N.nm σ 0 ((N.Lap σ+(-S.lin t₀ u+N.scal σ (-s))) v)) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-t₀| ≤ δ →
      ∃ v : N.sect σ, (∀ p, v.1 p ∈ S.O) ∧ N.Lap σ v = S.val t v := by
  obtain ⟨r₀,𝒦,hr₀,h,sub⟩ := exists_range hu
  have lowL : Low (S.lin t₀ u) := lin_low t₀ hu
  set T : N.sect σ →ₗ[ℝ] N.sect σ := -S.lin t₀ u with hT
  have lowT : Low T := fun k => by
    obtain ⟨C,C0,hC⟩ := lowL k
    refine ⟨C,C0,fun v => ?_⟩
    change N.nm σ k (-(S.lin t₀ u v)) ≤ _
    rw [map_neg_eq_map]; exact hC v
  have surj := linear R lowT hc
  have hc₀ : ∀ v, N.nm σ 0 v ≤ c*N.nm σ 0 ((N.Lap σ+T) v) := fun v => by
    have := hc 0 le_rfl v
    have e : T+N.scal σ (-0) = T := by
      rw [neg_zero,scal,zero_smul,add_zero]
    rwa [e] at this
  obtain ⟨C₁,C₁0,hC₁⟩ := regular lowT hc₀ 0
  -- the constants
  set η := 1/(2*(C₁+1)) with hη
  have η0 : 0 < η := by positivity
  have Cη : C₁*η ≤ 1/2 := by
    rw [hη,mul_one_div,div_le_iff₀ (by positivity)]; linarith
  obtain ⟨r,r0,rle,near⟩ := near_lin hr₀ h sub ht₀ η0
  obtain ⟨δ,δ0,par⟩ := near_par hr₀ h sub ht₀ (η := η*r) (by positivity)
  refine ⟨min r δ,lt_min r0 δ0,fun t ht tt => ?_⟩
  have near := near t ht (tt.trans (min_le_left _ _))
  have par := par t ht (tt.trans (min_le_right _ _))
  -- the iteration
  let Q : N.sect σ → N.sect σ := fun k => S.val t (u+k)-S.val t₀ u-S.lin t₀ u k
  let G := Function.surjInv surj
  have hG : ∀ f, (N.Lap σ+T) (G f) = f := Function.surjInv_eq surj
  let K : ℕ → N.sect σ := fun m => (fun k => G (Q k))^[m] 0
  have K0 : K 0 = 0 := rfl
  have Ks : ∀ m, K (m+1) = G (Q (K m)) := fun m => Function.iterate_succ_apply' _ _ _
  have LK : ∀ m, (N.Lap σ+T) (K (m+1)) = Q (K m) := fun m => by rw [Ks,hG]
  have QQ : ∀ k k', Q k-Q k' = S.val t (u+k)-S.val t (u+k')-S.lin t₀ u (k-k') := fun k k' => by
    simp only [Q,map_sub]; abel
  have Q0 : Q 0 = S.val t u-S.val t₀ u := by
    simp only [Q,add_zero,map_zero,sub_zero]
  -- the differences decrease
  have small : ∀ m, N.nm σ 1 (K m) ≤ r*(1-(1/2)^m) ∧
      N.nm σ 1 (K (m+1)-K m) ≤ r*(1/2)^(m+1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [K0],?_⟩
      rw [K0,sub_zero]
      refine (hC₁ _).trans ?_
      rw [LK,K0,Q0]
      calc C₁*N.nm σ 0 (S.val t u-S.val t₀ u) ≤ C₁*(η*r) := mul_le_mul_of_nonneg_left par C₁0
        _ = C₁*η*r := by ring
        _ ≤ 1/2*r := mul_le_mul_of_nonneg_right Cη r0.le
        _ = _ := by ring
    | succ m ih =>
      obtain ⟨h₁,h₂⟩ := ih
      have p : (0 : ℝ) < (1/2)^m := by positivity
      have q : (0 : ℝ) < (1/2)^(m+1) := by positivity
      have b₁ : N.nm σ 1 (K (m+1)) ≤ r*(1-(1/2)^(m+1)) := by
        have e : K (m+1) = K m+(K (m+1)-K m) := (add_sub_cancel _ _).symm
        rw [e]
        refine (map_add_le_add _ _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
        rw [pow_succ]; ring
      refine ⟨b₁,?_⟩
      have le₁ : N.nm σ 1 (K (m+1)) ≤ r := b₁.trans (by nlinarith)
      have le₀ : N.nm σ 1 (K m) ≤ r := h₁.trans (by nlinarith)
      refine (hC₁ _).trans ?_
      rw [map_sub,LK,LK,QQ]
      calc _ ≤ C₁*(η*N.nm σ 1 (K (m+1)-K m)) := mul_le_mul_of_nonneg_left (near _ _ le₁ le₀) C₁0
        _ ≤ C₁*(η*(r*(1/2)^(m+1))) := by gcongr
        _ = C₁*η*(r*(1/2)^(m+1)) := by ring
        _ ≤ 1/2*(r*(1/2)^(m+1)) := mul_le_mul_of_nonneg_right Cη (by positivity)
        _ = _ := by rw [pow_succ _ (m+1)]; ring
  have Kr : ∀ m, N.nm σ 1 (K m) ≤ r := fun m => (small m).1.trans (by
    have : (0 : ℝ) < (1/2)^m := by positivity
    nlinarith)
  have wK : ∀ m, Within 𝒦 (u+K m) := fun m => near_within sub ((Kr m).trans rle)
  -- the bounds of all orders
  have bd : ∀ n, ∃ M, 0 ≤ M ∧ ∀ m, N.nm σ (n+1) (K m) ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨r,r0.le,Kr⟩
    | succ n ih =>
      obtain ⟨M,M0,hM⟩ := ih
      set U := N.nm σ (n+2) u
      have U0 : 0 ≤ U := apply_nonneg _ _
      obtain ⟨C,C0,hC⟩ := h.tame n (m := U+M) (by positivity)
      obtain ⟨A,A0,hA⟩ := lowL (n+1)
      set P := N.nm σ (n+1) (S.val t₀ u)
      have P0 : 0 ≤ P := apply_nonneg _ _
      obtain ⟨D,D0,hD⟩ := elliptic_low lowT (n+1) (ε := 1/(2*(C+A+1))) (by positivity)
      have next : ∀ m, N.nm σ (n+2) (K (m+1)) ≤
          1/2*N.nm σ (n+2) (K m)+(C*(1+U)+P+D*M) := by
        intro m
        set Z := N.nm σ (n+2) (K m)
        have Z0 : 0 ≤ Z := apply_nonneg _ _
        have b₁ : N.nm σ (n+1) (S.val t (u+K m)) ≤ C*(1+(U+Z)) := by
          refine (hC t ht (u+K m) (wK m) ?_).trans ?_
          · exact (map_add_le_add _ _ _).trans (add_le_add (nm_mono (Nat.le_succ _) u) (hM m))
          · gcongr; exact map_add_le_add _ _ _
        have b₂ : N.nm σ (n+1) (Q (K m)) ≤ C*(1+(U+Z))+P+A*Z := by
          refine (map_sub_le_add _ _ _).trans (add_le_add ((map_sub_le_add _ _ _).trans
            (add_le_add b₁ le_rfl)) (hA _))
        have b₃ := hD (K (m+1))
        rw [LK] at b₃
        have d : 0 < 2*(C+A+1) := by positivity
        have i₁ : 1/(2*(C+A+1)) ≤ 1 := by rw [div_le_one d]; linarith
        have b₄ : 1/(2*(C+A+1))*N.nm σ (n+1) (Q (K m)) ≤ 1/2*Z+(C*(1+U)+P) := by
          calc _ ≤ 1/(2*(C+A+1))*(C*(1+(U+Z))+P+A*Z) := by gcongr
            _ = 1/2*((C+A)/(C+A+1))*Z+1/(2*(C+A+1))*(C*(1+U)+P) := by field_simp; ring
            _ ≤ 1/2*1*Z+1*(C*(1+U)+P) := by
                have : (C+A)/(C+A+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                gcongr
            _ = _ := by ring
        have b₅ : D*N.nm σ (n+1) (K (m+1)) ≤ D*M := mul_le_mul_of_nonneg_left (hM _) D0
        change N.nm σ (n+1+1) (K (m+1)) ≤ _
        linarith
      refine ⟨2*(C*(1+U)+P+D*M),by positivity,fun m => ?_⟩
      induction m with
      | zero => rw [K0,map_zero]; positivity
      | succ m ih => have := next m; linarith
  -- the limit
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have bd' : ∀ n, ∃ M, ∀ m, N.nm σ n (K m) ≤ M := fun n => by
    obtain ⟨M,-,hM⟩ := bd n
    exact ⟨M,fun m => (nm_mono (Nat.le_succ n) _).trans (hM m)⟩
  obtain ⟨k,hk⟩ := compact_nm 𝒰 K bd'
  obtain ⟨k',hk'⟩ := compact_nm 𝒰 (fun m => K (m+1)) fun n => by
    obtain ⟨M,hM⟩ := bd' n
    exact ⟨M,fun m => hM _⟩
  have diff : Tendsto (fun m => N.nm σ 1 (K (m+1)-K m)) 𝒰 (𝓝 0) := by
    refine Tendsto.mono_left ?_ at'
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun m => (small m).2) ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul r
  have const : ∀ x : ℝ, Tendsto (fun _ : ℕ => x) (𝒰 : Filter ℕ) (𝓝 x) := fun x => tendsto_const_nhds
  obtain rfl : k = k' := by
    have q := le_of_tendsto_of_tendsto (const (N.nm σ 0 (k-k'))) ((hk 0).add (diff.add (hk' 0)))
      (Eventually.of_forall fun m => by
        beta_reduce
        have e : k-k' = -(K m-k)+(-(K (m+1)-K m)+(K (m+1)-k')) := by abel
        rw [e]
        refine (map_add_le_add _ _ _).trans (add_le_add (map_neg_eq_map _ _).le
          ((map_add_le_add _ _ _).trans (add_le_add ?_ le_rfl)))
        rw [map_neg_eq_map]; exact nm_mono zero_le_one _)
    exact sub_eq_zero.mp (nm_sep (by simpa using q))
  have kr : N.nm σ 1 k ≤ r := by
    have q := le_of_tendsto_of_tendsto (const (N.nm σ 1 k)) ((hk 1).const_add r)
      (Eventually.of_forall fun m => by
        beta_reduce
        have e : k = K m-(K m-k) := (sub_sub_cancel _ _).symm
        calc N.nm σ 1 k = N.nm σ 1 (K m-(K m-k)) := by rw [← e]
          _ ≤ N.nm σ 1 (K m)+N.nm σ 1 (K m-k) := map_sub_le_add _ _ _
          _ ≤ _ := add_le_add (Kr m) le_rfl)
    simpa using q
  have solves : (N.Lap σ+T) k = Q k := by
    obtain ⟨B,-,hB⟩ := low_bound lowT
    have q := le_of_tendsto_of_tendsto (const (N.nm σ 0 ((N.Lap σ+T) k-Q k)))
      (((hk' 2).const_mul B).add ((hk 1).const_mul η)) (Eventually.of_forall fun m => by
        beta_reduce
        have e : (N.Lap σ+T) k-Q k = -((N.Lap σ+T) (K (m+1)-k))+(Q (K m)-Q k) := by
          rw [map_sub,LK]; abel
        rw [e]
        refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
        · rw [map_neg_eq_map]; exact hB _
        · rw [QQ]; exact near _ _ (Kr m) kr)
    exact sub_eq_zero.mp (nm_sep (by simpa using q))
  refine ⟨u+k,h.mem (near_within sub (kr.trans rle)),?_⟩
  have e : N.Lap σ k = Q k+S.lin t₀ u k := by
    rw [← solves]
    change _ = N.Lap σ k+(-(S.lin t₀ u k))+S.lin t₀ u k
    rw [neg_add_cancel_right]
  rw [map_add,eq,e]
  simp only [Q]; abel

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net.Semi
end
