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

public import LeanK6.Rigidity.HarmonicForms.Glue
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

set_option autoImplicit false

/-! §4.1. Smooth equivariant metrics on a representation, the maximum
principle for equivariant functions, and the bound for the operator minus
a large constant in the supremum norm. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

theorem twice_max {f : ℝ → ℝ} {b c : ℝ} (hf : Twice f b c) (h : IsLocalMax f 0) :
    b = 0 ∧ c ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := hf.neg.localMin h.neg
  exact ⟨neg_eq_zero.mp h₁,by linarith⟩

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem twice_form {H : ℝ → E →L[ℝ] E} {U : ℝ → E} {H₁ H₂ : E →L[ℝ] E} {U₁ U₂ : E}
    (hH : Twice H H₁ H₂) (hU : Twice U U₁ U₂) : Twice (fun t => ⟪H t (U t),U t⟫)
      (⟪H₁ (U 0)+H 0 U₁,U 0⟫+⟪H 0 (U 0),U₁⟫)
      (⟪H₂ (U 0)+(2 : ℝ) • H₁ U₁+H 0 U₂,U 0⟫+2*⟪H₁ (U 0)+H 0 U₁,U₁⟫+⟪H 0 (U 0),U₂⟫) :=
  (Twice.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hH hU).bilin (innerSL ℝ) hU
end

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}

/-- A continuous invariant function takes its largest value in a chart. -/
theorem exists_max [Nonempty N.ι] {f : X → ℝ} (inv : ∀ (g : Γ) p, f (g • p) = f p)
    (cont : ∀ i, ContinuousOn (fun x => f (N.c i x)) (closedBall 0 1)) :
    ∃ i, ∃ x ∈ closedBall (0 : W) 1, ∀ p, f p ≤ f (N.c i x) := by
  choose x hx mx using fun i => (isCompact_closedBall (0 : W) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ (cont i)
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ (fun i => f (N.c i (x i)))
    Finset.univ_nonempty
  refine ⟨i,x i,hx i,fun p => ?_⟩
  obtain ⟨g,j,y,hy,rfl⟩ := N.cover p
  rw [inv]
  exact (mx j (ball_subset_closedBall hy)).trans (hi j (Finset.mem_univ j))

section Euclidean
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : Γ →* (E →L[ℝ] E))

theorem rep_inv (g : Γ) (v : E) : ρ g⁻¹ (ρ g v) = v := by
  change (ρ g⁻¹*ρ g) v = v
  rw [← map_mul,inv_mul_cancel,map_one]; rfl

theorem rep_inv' (g : Γ) (v : E) : ρ g (ρ g⁻¹ v) = v := by
  change (ρ g*ρ g⁻¹) v = v
  rw [← map_mul,mul_inv_cancel,map_one]; rfl

/-- The action on bilinear forms, written as operators. -/
def twist : Γ →* ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) where
  toFun g := ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
    (ContinuousLinearMap.adjoint (ρ g⁻¹)) (ρ g⁻¹)
  map_one' := by
    refine ContinuousLinearMap.ext fun B => ?_
    rw [ContinuousLinearMap.mulLeftRight_apply,inv_one,map_one]
    have : ContinuousLinearMap.adjoint (1 : E →L[ℝ] E) = 1 :=
      ContinuousLinearMap.adjoint_id
    rw [this,one_mul,mul_one]; rfl
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun B => ?_
    change _ = ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
      (ContinuousLinearMap.adjoint (ρ g⁻¹)) (ρ g⁻¹) (ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (ContinuousLinearMap.adjoint (ρ h⁻¹)) (ρ h⁻¹) B)
    rw [ContinuousLinearMap.mulLeftRight_apply,ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.mulLeftRight_apply,mul_inv_rev,map_mul]
    have : ContinuousLinearMap.adjoint (ρ h⁻¹*ρ g⁻¹) =
      ContinuousLinearMap.adjoint (ρ g⁻¹)*ContinuousLinearMap.adjoint (ρ h⁻¹) :=
        ContinuousLinearMap.adjoint_comp _ _
    rw [this]; simp only [mul_assoc]

theorem twist_apply (g : Γ) (B : E →L[ℝ] E) (v w : E) :
    ⟪twist ρ g B v,w⟫ = ⟪B (ρ g⁻¹ v),ρ g⁻¹ w⟫ := by
  change ⟪ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
    (ContinuousLinearMap.adjoint (ρ g⁻¹)) (ρ g⁻¹) B v,w⟫ = _
  rw [ContinuousLinearMap.mulLeftRight_apply]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

variable {ρ}

theorem twist_smul (g : Γ) (B : E →L[ℝ] E) (v w : E) :
    ⟪twist ρ g B (ρ g v),ρ g w⟫ = ⟪B v,w⟫ := by rw [twist_apply,rep_inv,rep_inv]

/-- A smooth equivariant metric. -/
theorem exists_metric (N : Net Γ X W) (ρ : Γ →* (E →L[ℝ] E)) :
    ∃ (H : N.sect (twist ρ)) (c : ℝ), 0 < c ∧ (∀ p v w, ⟪H.1 p v,w⟫ = ⟪v,H.1 p w⟫) ∧
      ∀ i, ∀ x ∈ closedBall (0 : W) 2, ∀ v, c*‖v‖^2 ≤ ⟪H.1 (N.c i x) v,v⟫ := by
  classical
  have hb : Bump (fun x => bump₁ W x • (1 : E →L[ℝ] E)) := ⟨(bump₁ W).contDiff.smul contDiff_const,
    fun x hx => by beta_reduce; rw [bump₁_bump.2 x hx,zero_smul]⟩
  have value : ∀ i p v w, ⟪N.av (twist ρ) i (fun x => bump₁ W x • (1 : E →L[ℝ] E)) p v,w⟫ =
      ∑ᶠ g : Γ, N.ext i (bump₁ W) (g⁻¹ • p) * ⟪ρ g⁻¹ v,ρ g⁻¹ w⟫ := by
    intro i p v w
    have m := ((((innerSL ℝ).flip w).comp
      (ContinuousLinearMap.apply ℝ E v) : (E →L[ℝ] E) →L[ℝ] ℝ).toLinearMap.toAddMonoidHom).map_finsum
        (av_support (ρ := twist ρ) i (fun x => bump₁ W x • (1 : E →L[ℝ] E)) p)
    refine Eq.trans m (finsum_congr fun g => ?_)
    change ⟪twist ρ g (N.ext i (fun x => bump₁ W x • (1 : E →L[ℝ] E)) (g⁻¹ • p)) v,w⟫ = _
    rw [twist_apply]
    by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • p
    · obtain ⟨x,hx,ex⟩ := ex
      rw [← ex,ext_at i _ hx,ext_at i _ hx,Rotations.total,Rotations.total,← Finset.sum_smul]
      exact real_inner_smul_left _ _ _
    · push Not at ex
      rw [ext_none i _ ex,ext_none i _ ex,zero_mul]
      exact inner_zero_left _
  have fin : ∀ i p v w, (Function.support fun g : Γ =>
      N.ext i (bump₁ W) (g⁻¹ • p) * ⟪ρ g⁻¹ v,ρ g⁻¹ w⟫).Finite := fun i p v w =>
    (N.av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (bump₁ W) p).subset fun g hg h0 => hg (by
      change N.ext i (bump₁ W) (g⁻¹ • p) = 0 at h0
      beta_reduce; rw [h0,zero_mul])
  let H : N.sect (twist ρ) := ∑ i, avS (twist ρ) i _ hb
  have Hv : ∀ p v w, ⟪H.1 p v,w⟫ = ∑ i, ∑ᶠ g : Γ,
      N.ext i (bump₁ W) (g⁻¹ • p) * ⟪ρ g⁻¹ v,ρ g⁻¹ w⟫ := by
    intro p v w
    have e : H.1 p = ∑ i, N.av (twist ρ) i (fun x => bump₁ W x • (1 : E →L[ℝ] E)) p := by
      change (∑ i, avS (twist ρ) i _ hb : N.sect (twist ρ)).1 p = _
      rw [Submodule.coe_sum,Finset.sum_apply]; rfl
    have e' : H.1 p v = ∑ i, N.av (twist ρ) i (fun x => bump₁ W x • (1 : E →L[ℝ] E)) p v := by
      rw [e]; exact map_sum (ContinuousLinearMap.apply ℝ E v) _ _
    rw [e',sum_inner]
    exact Finset.sum_congr rfl fun i _ => value i p v w
  -- the constants
  let F : Finset Γ := Finset.univ.biUnion fun q : N.ι × N.ι => (N.finite q.1 q.2).toFinset
  set K := 1+∑ g ∈ F, ‖ρ g‖ with hK
  have K0 : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨H,1/K^2,by positivity,fun p v w => ?_,fun j y hy v => ?_⟩
  · rw [Hv,real_inner_comm,Hv]
    exact Finset.sum_congr rfl fun i _ => finsum_congr fun g => by rw [real_inner_comm]
  · obtain ⟨g,i,x,hx,e⟩ := N.cover (N.c j y)
    have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
    have term : ∀ i (g : Γ), 0 ≤ N.ext i (bump₁ W) (g⁻¹ • N.c j y) * ⟪ρ g⁻¹ v,ρ g⁻¹ v⟫ :=
      fun i g => mul_nonneg (N.ext_nonneg (fun _ => (bump₁ W).nonneg) _) real_inner_self_nonneg
    rw [Hv]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => finsum_nonneg (term i))
      (Finset.mem_univ i))
    refine le_trans ?_ (single_le_finsum g (fin i (N.c j y) v v) (term i))
    rw [← e,inv_smul_smul,ext_at i _ hx',real_inner_self_eq_norm_sq]
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (N.one_le_local i hx))
    have mem : g ∈ F := Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,
      (Set.Finite.mem_toFinset _).mpr ⟨x,hx',y,two_sub hy,e.symm⟩⟩
    have n₁ : ‖ρ g‖ ≤ K := (Finset.single_le_sum (f := fun g => ‖ρ g‖)
      (fun _ _ => norm_nonneg _) mem).trans (by rw [hK]; linarith)
    have n₂ : ‖v‖ ≤ K*‖ρ g⁻¹ v‖ := by
      calc ‖v‖ = ‖ρ g (ρ g⁻¹ v)‖ := by rw [rep_inv']
        _ ≤ ‖ρ g‖*‖ρ g⁻¹ v‖ := (ρ g).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right n₁ (norm_nonneg _)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    calc ‖v‖^2 ≤ (K*‖ρ g⁻¹ v‖)^2 := by gcongr
      _ = _ := by ring
end Euclidean

/-- The bounds for the derivatives along a line. -/
theorem line_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : W → V} {B : Set W}
    {M : ℝ} (h : Below 2 B f M) {x : W} (hx : x ∈ B) (ξ : W) :
    ‖fderiv ℝ f x ξ‖ ≤ M*‖ξ‖ ∧ ‖hess f x ξ ξ‖ ≤ M*‖ξ‖^2 := by
  have h₁ := (below_succ.mp h).2
  refine ⟨((fderiv ℝ f x).le_opNorm ξ).trans
    (mul_le_mul_of_nonneg_right (h₁.point hx) (norm_nonneg _)),?_⟩
  have h₂ : ‖hess f x‖ ≤ M := (below_succ.mp h₁).2.point hx
  calc ‖hess f x ξ ξ‖ ≤ ‖hess f x‖*‖ξ‖*‖ξ‖ := (hess f x).le_opNorm₂ ξ ξ
    _ ≤ M*‖ξ‖*‖ξ‖ := by gcongr
    _ = _ := by ring

section Euclidean
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inequality at a point where the square of a function is largest. -/
theorem touch_line {H : ℝ → E →L[ℝ] E} {U : ℝ → E} {H₁ H₂ : E →L[ℝ] E} {U₁ U₂ : E} {c A s : ℝ}
    (hH : Twice H H₁ H₂) (hU : Twice U U₁ U₂) (hc : 0 < c)
    (symm : ∀ v w, ⟪H 0 v,w⟫ = ⟪v,H 0 w⟫) (low : ∀ v, c*‖v‖^2 ≤ ⟪H 0 v,v⟫)
    (h₁ : ‖H₁‖ ≤ A*s) (h₂ : ‖H₂‖ ≤ A*s^2) (m : IsLocalMax (fun t => ⟪H t (U t),U t⟫) 0) :
    2*⟪H 0 U₂,U 0⟫ ≤ (A+2*A^2/c)*s^2*‖U 0‖^2 := by
  have h := (twice_max (twice_form hH hU) m).2
  have p : ∀ v w : E, -(‖H₁‖*‖v‖*‖w‖) ≤ ⟪H₁ v,w⟫ := fun v w => by
    have := (abs_le.mp ((abs_real_inner_le_norm (H₁ v) w).trans
      (mul_le_mul_of_nonneg_right (H₁.le_opNorm v) (norm_nonneg _)))).1
    exact this
  have q : -(‖H₂‖*‖U 0‖*‖U 0‖) ≤ ⟪H₂ (U 0),U 0⟫ :=
    (abs_le.mp ((abs_real_inner_le_norm (H₂ (U 0)) (U 0)).trans
      (mul_le_mul_of_nonneg_right (H₂.le_opNorm (U 0)) (norm_nonneg _)))).1
  have e : ⟪H 0 (U 0),U₂⟫ = ⟪H 0 U₂,U 0⟫ := by rw [symm,real_inner_comm]
  rw [inner_add_left,inner_add_left,inner_add_left,real_inner_smul_left,e] at h
  have l := low U₁
  have p₁ := p U₁ (U 0)
  have p₂ := p (U 0) U₁
  set a := ‖U₁‖
  set b := ‖U 0‖
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := norm_nonneg _
  have r₁ : ‖H₁‖*a*b ≤ A*s*a*b := by gcongr
  have r₂ : ‖H₁‖*b*a ≤ A*s*a*b := by
    calc ‖H₁‖*b*a = ‖H₁‖*a*b := by ring
      _ ≤ _ := r₁
  have r₃ : ‖H₂‖*b*b ≤ A*s^2*b*b := by gcongr
  have sq : 4*(A*s*a*b) ≤ 2*(c*a^2)+2*A^2/c*s^2*b^2 := by
    have k : 0 ≤ 2/c*(c*a-A*s*b)^2 := by positivity
    have k' : 2/c*(c*a-A*s*b)^2 = 2*(c*a^2)-4*(A*s*a*b)+2*A^2/c*s^2*b^2 := by
      field_simp; ring
    linarith
  have fin : (A+2*A^2/c)*s^2*b^2 = A*s^2*b*b+2*A^2/c*s^2*b^2 := by ring
  rw [fin]
  linarith

/-- The bound for the operator minus a large constant. -/
theorem sup_bound (N : Net Γ X W) (ρ : Γ →* (E →L[ℝ] E)) : ∃ l C, 0 < l ∧ 0 ≤ C ∧ ∀ t, l ≤ t →
    ∀ u : N.sect ρ, t*N.nm ρ 0 u ≤ C*N.nm ρ 0 ((N.Lap ρ+N.scal ρ (-t)) u) := by
  rcases isEmpty_or_nonempty N.ι with em | ne
  · refine ⟨1,0,one_pos,le_rfl,fun t ht u => ?_⟩
    have : N.nm ρ 0 u ≤ 0 := nm_le le_rfl fun i => isEmptyElim i
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans ht) this
  obtain ⟨H,c,c0,symm,low⟩ := N.exists_metric ρ
  set A := N.nm (twist ρ) 2 H with hA
  have A0 : 0 ≤ A := apply_nonneg _ _
  set K := ∑ i, N.κ i with hK
  have K0 : 0 ≤ K := Finset.sum_nonneg fun i _ => (N.pos i).le
  set n : ℝ := (finrank ℝ W : ℝ)
  set Q := K*((A+2*A^2/c)*(n*(5/4))) with hQ
  have Q0 : 0 ≤ Q := by positivity
  refine ⟨Q/c+1,2*(1+A/c)^2,by positivity,by positivity,fun t ht u => ?_⟩
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set f := (N.Lap ρ+N.scal ρ (-t)) u with hf
  set F := N.nm ρ 0 f
  have F0 : 0 ≤ F := apply_nonneg _ _
  -- the largest value of the square
  let φ : X → ℝ := fun p => ⟪H.1 p (u.1 p),u.1 p⟫
  have inv : ∀ (g : Γ) p, φ (g • p) = φ p := fun g p => by
    change ⟪H.1 (g • p) (u.1 (g • p)),u.1 (g • p)⟫ = _
    rw [H.2.2,u.2.2,twist_smul]
  have cφ : ∀ i, ContinuousOn (fun x => φ (N.c i x)) (closedBall 0 1) := fun i => by
    have h₁ := (H.2.1 i).continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))
    have h₂ := (u.2.1 i).continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))
    exact ContinuousOn.inner (𝕜 := ℝ) (h₁.clm_apply h₂) h₂
  obtain ⟨i,x,hx1,mx⟩ := exists_max inv cφ
  have hx2 : x ∈ closedBall (0 : W) 2 := closedBall_subset_closedBall (by norm_num) hx1
  have hx3 : x ∈ closedBall (0 : W) 3 := closedBall_subset_closedBall (by norm_num) hx1
  have hx4 : x ∈ ball (0 : W) 4 := two_sub hx2
  set R : W → E →L[ℝ] E := fun z => H.1 (N.c i z) with hR
  set S : W → E := fun z => u.1 (N.c i z) with hS
  have dR : ContDiffAt ℝ 2 R x := smooth_at isOpen_ball (H.2.1 i) hx4 2
  have dS : ContDiffAt ℝ 2 S x := smooth_at isOpen_ball (u.2.1 i) hx4 2
  obtain ⟨ξ,hξ⟩ := exists_frame ((N.mild i).symm x hx3) fun v =>
    le_trans (by positivity) ((N.mild i).low x hx3 v)
  have each : ∀ k, 2*⟪R x (hess S x (ξ k) (ξ k)),S x⟫ ≤ (A+2*A^2/c)*‖ξ k‖^2*‖S x‖^2 := by
    intro k
    obtain ⟨b₁,b₂⟩ := line_bound (nm_spec H 2 i) hx2 (ξ k)
    have := touch_line (c := c) (A := A) (s := ‖ξ k‖) (twice_line dR (ξ k)) (twice_line dS (ξ k)) c0
      (by simpa using symm (N.c i x)) (by simpa using low i x hx2) b₁ b₂
      (Eventually.of_forall fun s => by
        simpa using mx (N.c i (x+s • ξ k)))
    simpa using this
  have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => each k
  rw [← Finset.mul_sum,← sum_inner,← map_sum,hξ.lapl,← Finset.sum_mul,← Finset.mul_sum] at sum
  have lap : N.κ i • lapl (N.a i) S x = f.1 (N.c i x)+t • S x := by
    have e₁ : f.1 (N.c i x) = N.lap u.1 (N.c i x)+(-t) • u.1 (N.c i x) := rfl
    rw [e₁,lap_chart u.2 i hx4,neg_smul,neg_add_cancel_right]
  set b := ‖S x‖
  have b0 : 0 ≤ b := norm_nonneg _
  have fb : ‖f.1 (N.c i x)‖ ≤ F := (nm_spec f 0 i).point hx2
  have Rb : ‖R x‖ ≤ A := (nm_spec H 2 i).point hx2
  have key : t*c*b ≤ 2*A*F := by
    have ns := hξ.norm_sum ((N.mild i).up x hx3)
    have s₁ : 2*(N.κ i*⟪R x (lapl (N.a i) S x),S x⟫) ≤ Q*b^2 := by
      have κK : N.κ i ≤ K := Finset.single_le_sum (fun i _ => (N.pos i).le) (Finset.mem_univ i)
      have κ0 := (N.pos i).le
      calc 2*(N.κ i*⟪R x (lapl (N.a i) S x),S x⟫) = N.κ i*(2*⟪R x (lapl (N.a i) S x),S x⟫) := by ring
        _ ≤ N.κ i*((A+2*A^2/c)*(n*(5/4))*b^2) := by
            refine mul_le_mul_of_nonneg_left (sum.trans ?_) κ0
            gcongr
        _ ≤ K*((A+2*A^2/c)*(n*(5/4))*b^2) := by gcongr
        _ = _ := by rw [hQ]; ring
    have s₂ : N.κ i*⟪R x (lapl (N.a i) S x),S x⟫ = ⟪R x (f.1 (N.c i x)),S x⟫+t*⟪R x (S x),S x⟫ := by
      rw [← real_inner_smul_left,← map_smul,lap,map_add,map_smul,inner_add_left,
        real_inner_smul_left]
    have s₃ : -(A*F*b) ≤ ⟪R x (f.1 (N.c i x)),S x⟫ := by
      have := (abs_le.mp ((abs_real_inner_le_norm (R x (f.1 (N.c i x))) (S x)).trans
        (mul_le_mul_of_nonneg_right ((R x).le_opNorm _) (norm_nonneg _)))).1
      refine le_trans (neg_le_neg ?_) this
      change ‖R x‖*‖f.1 (N.c i x)‖*b ≤ _
      gcongr
    have s₄ : t*(c*b^2) ≤ t*⟪R x (S x),S x⟫ := mul_le_mul_of_nonneg_left (low i x hx2 _) t0.le
    have s₅ : Q*b^2 ≤ t*c*b^2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
      have : Q/c ≤ t := by linarith
      exact (div_le_iff₀ c0).mp this
    have s₆ : t*c*b*b ≤ 2*A*F*b := by
      rw [s₂] at s₁
      have : t*c*b*b = t*(c*b^2) := by ring
      have : t*c*b^2 = t*(c*b^2) := by ring
      linarith
    rcases b0.eq_or_lt with z | p
    · rw [← z,mul_zero]; positivity
    · exact le_of_mul_le_mul_right s₆ p
  -- the bound at every point
  have all : ∀ j, ∀ y ∈ closedBall (0 : W) 2, t*‖u.1 (N.c j y)‖ ≤ 2*(1+A/c)^2*F := by
    intro j y hy
    have h₁ := (low j y hy (u.1 (N.c j y))).trans (mx (N.c j y))
    have h₂ : φ (N.c i x) ≤ A*b^2 := by
      have : φ (N.c i x) ≤ ‖R x‖*b*b := (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((R x).le_opNorm _) b0)
      refine this.trans ?_
      calc ‖R x‖*b*b ≤ A*b*b := by gcongr
        _ = _ := by ring
    have h₃ : c*‖u.1 (N.c j y)‖^2 ≤ A*b^2 := h₁.trans h₂
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have h₄ : (t*c*b)^2 ≤ (2*A*F)^2 := by gcongr
    have h₅ : (t*‖u.1 (N.c j y)‖)^2 ≤ 4*(A/c)^3*F^2 := by
      have : c^3*(t*‖u.1 (N.c j y)‖)^2 ≤ c^3*(4*(A/c)^3*F^2) := by
        calc c^3*(t*‖u.1 (N.c j y)‖)^2 = (t*c)^2*(c*‖u.1 (N.c j y)‖^2) := by ring
          _ ≤ (t*c)^2*(A*b^2) := by gcongr
          _ = A*(t*c*b)^2 := by ring
          _ ≤ A*(2*A*F)^2 := by gcongr
          _ = _ := by field_simp; ring
      exact le_of_mul_le_mul_left this (by positivity)
    refine h₅.trans ?_
    have g : 0 ≤ A/c := by positivity
    calc 4*(A/c)^3*F^2 ≤ 4*(1+A/c)^3*F^2 := by gcongr; linarith
      _ ≤ 4*(1+A/c)^4*F^2 := by
          have : (1+A/c)^3 ≤ (1+A/c)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
          gcongr
      _ = _ := by ring
  have : N.nm ρ 0 u ≤ 2*(1+A/c)^2*F/t := nm_le (by positivity) fun j => below_zero.mpr
    fun y hy => by rw [le_div_iff₀ t0,mul_comm]; exact all j y hy
  rw [le_div_iff₀ t0,mul_comm] at this
  exact this
end Euclidean

section Change
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] (e : V ≃L[ℝ] V') (ρ : Γ →* (V →L[ℝ] V))

/-- A representation carried to an isomorphic space. -/
def carry : Γ →* (V' →L[ℝ] V') where
  toFun g := ((e : V →L[ℝ] V').comp (ρ g)).comp (e.symm : V' →L[ℝ] V)
  map_one' := ContinuousLinearMap.ext fun v => by
    rw [map_one]; exact e.apply_symm_apply v
  map_mul' g h := ContinuousLinearMap.ext fun v => by
    rw [map_mul]
    change e (ρ g (ρ h (e.symm v))) = e (ρ g (e.symm (e (ρ h (e.symm v)))))
    rw [e.symm_apply_apply]

theorem carry_apply (g : Γ) (v : V) : carry e ρ g (e v) = e (ρ g v) := by
  change e (ρ g (e.symm (e v))) = _
  rw [e.symm_apply_apply]

variable {ρ}

/-- An equivariant function with values in an isomorphic space. -/
def carryS (u : N.sect ρ) : N.sect (carry e ρ) :=
  ⟨fun p => e (u.1 p),fun i => (e : V →L[ℝ] V').contDiff.comp_contDiffOn (u.2.1 i),fun g p => by
    beta_reduce; rw [u.2.2,carry_apply]⟩

theorem carry_nm (u : N.sect ρ) :
    N.nm (carry e ρ) 0 (carryS e u) ≤ ‖(e : V →L[ℝ] V')‖*N.nm ρ 0 u :=
  nm_le (mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun i => below_zero.mpr fun _ hx =>
    ((e : V →L[ℝ] V').le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((nm_spec u 0 i).point hx) (norm_nonneg _))

theorem carry_nm' (u : N.sect ρ) :
    N.nm ρ 0 u ≤ ‖(e.symm : V' →L[ℝ] V)‖*N.nm (carry e ρ) 0 (carryS e u) :=
  nm_le (mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun i => below_zero.mpr fun _ hx => by
    have h₁ := (nm_spec (carryS e u) 0 i).point hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    refine le_trans (le_of_eq ?_) (ContinuousLinearMap.le_opNorm _ _)
    exact congrArg norm (e.symm_apply_apply _).symm

theorem carry_lap (u : N.sect ρ) (t : ℝ) :
    carryS e ((N.Lap ρ+N.scal ρ t) u) =
      (N.Lap (carry e ρ)+N.scal (carry e ρ) t) (carryS e u) := by
  refine Subtype.ext (funext fun p => ?_)
  change e (N.lap u.1 p+t • u.1 p) = N.lap (fun p => (e : V →L[ℝ] V') (u.1 p)) p+t • e (u.1 p)
  rw [lap_map (e : V →L[ℝ] V') (sect_smooth u.2),map_add,map_smul]; rfl

/-- The operator minus a large constant is invertible, with the bound in the
supremum norm. -/
theorem resolvent [FiniteDimensional ℝ V] (S : N.Solver) (ρ : Γ →* (V →L[ℝ] V)) :
    N.Resolvent ρ := by
  obtain ⟨l,l0,hl⟩ := surj_large S ρ
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := toEuclidean
  set P := ‖(e : V →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)))‖
  set P' := ‖(e.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V)‖
  obtain ⟨l',C,-,C0,hC⟩ := N.sup_bound (carry e ρ)
  refine ⟨max l l',P'*(C*P),lt_max_of_lt_left l0,by positivity,
    fun t ht => ⟨hl t ((le_max_left _ _).trans ht),fun u => ?_⟩⟩
  have t0 : 0 ≤ t := l0.le.trans ((le_max_left _ _).trans ht)
  have h := hC t ((le_max_right _ _).trans ht) (carryS e u)
  rw [← carry_lap] at h
  calc t*N.nm ρ 0 u ≤ t*(P'*N.nm (carry e ρ) 0 (carryS e u)) :=
        mul_le_mul_of_nonneg_left (carry_nm' e u) t0
    _ = P'*(t*N.nm (carry e ρ) 0 (carryS e u)) := by ring
    _ ≤ P'*(C*(P*N.nm ρ 0 ((N.Lap ρ+N.scal ρ (-t)) u))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (carry_nm e _) C0
    _ = _ := by ring
end Change

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
