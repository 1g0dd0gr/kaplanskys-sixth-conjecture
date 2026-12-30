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

public import LeanK6.Rigidity.HarmonicForms.Hop
public import LeanK6.Rigidity.HarmonicForms.Corlette
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

set_option autoImplicit false

/-! §4.1. The harmonic operator with values in a representation is the
Laplace operator plus an operator of order one, and it satisfies the
maximum principle for the norm of the harmonic metric. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ →* (V →L[ℝ] V)}

/-- An operator given in the charts by smooth linear functions of the value
and the first derivatives has order at most one. -/
theorem low_of {T : N.sect σ →ₗ[ℝ] N.sect σ} {L : N.ι → W → (V × (W →L[ℝ] V) →L[ℝ] V)}
    (sL : ∀ i, ContDiffOn ℝ ∞ (L i) (ball 0 4))
    (h : ∀ u i, ∀ x ∈ ball (0 : W) 4, (T u).1 (N.c i x) = L i x (N.jet u.1 i x)) : Low T := by
  intro k
  choose M M1 hM using fun i => exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub
    (sL i) k
  have M0 := fun i => zero_le_one.trans (M1 i)
  refine ⟨∑ i, 2^k*M i*2,Finset.sum_nonneg fun i _ => by have := M0 i; positivity,fun v => ?_⟩
  have Q0 : 0 ≤ N.nm σ (k+1) v := apply_nonneg _ _
  refine nm_le (mul_nonneg (Finset.sum_nonneg fun i _ => by have := M0 i; positivity) Q0)
    fun i => ?_
  have b : Below k (closedBall 0 2) (N.jet v.1 i) (N.nm σ (k+1) v+N.nm σ (k+1) v) :=
    Semi.below_pair isOpen_ball two_sub (v.2.1 i)
      ((v.2.1 i).fderiv_of_isOpen isOpen_ball (by norm_num))
      ((nm_spec v (k+1) i).mono (Nat.le_succ k) subset_rfl le_rfl)
      (below_succ.mp (nm_spec v (k+1) i)).2
  have e := below_eval isOpen_ball two_sub (sL i) (jet_smooth v i) (hM i) b
  refine (e.congr isOpen_ball two_sub fun x hx => h v i x hx).mono le_rfl subset_rfl ?_
  have c₁ : 2^k*M i*2 ≤ ∑ i, 2^k*M i*2 := Finset.single_le_sum (f := fun i => 2^k*M i*2)
    (fun i _ => by have := M0 i; positivity) (Finset.mem_univ i)
  calc _ = 2^k*M i*2*N.nm σ (k+1) v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c₁ Q0
end Net

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P)

open Form Net

theorem Metric.box_smul (r : ℝ) {F : X → E} (hF : K.Smooth F) (p : X) :
    M.box (fun p => r • F p) p = r • M.box F p := by
  rw [Metric.box,Metric.box,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ := hess_map (r • ContinuousLinearMap.id ℝ E) hF p (bas K.E k) (bas K.E k)
  have h₂ := slope_map (r • ContinuousLinearMap.id ℝ E) hF p (centre_mem p)
  change hess (fun x => r • F (K.c p x)) 0 _ _ = r • _ at h₁
  change hess (fun x => r • F (K.c p x)) 0 _ _ = r • hess (fun x => F (K.c p x)) 0 _ _ at h₁
  change K.slope (fun p => r • F p) p 0 = _ at h₂
  rw [h₁,h₂,smul_add]
  change _+M.conn.val p 0 (bas K.E k) (r • K.slope F p 0 (bas K.E k)) = _
  rw [map_smul]

variable (s : K.Scale)

/-- The harmonic operator on affine functions, as an equivariant function. -/
def Metric.boxS {F : X → E} (hF : K.Affine P.ρ F) : s.net.sect P.ρ :=
  ⟨M.box F,s.mem_sect.mpr ⟨box_smooth M hF,box_equiv M hF⟩⟩

theorem Scale.affine (u : s.net.sect P.ρ) : K.Affine P.ρ u.1 :=
  Affine.of_equiv (s.mem_sect.mp u.2).1 u.2.2

/-- The harmonic operator on equivariant functions. -/
def Metric.boxL : s.net.sect P.ρ →ₗ[ℝ] s.net.sect P.ρ where
  toFun u := M.boxS s (s.affine u)
  map_add' u v := Subtype.ext (funext fun p =>
    M.box_add (s.affine u).smooth (s.affine v).smooth p)
  map_smul' r u := Subtype.ext (funext fun p => M.box_smul r (s.affine u).smooth p)

theorem Metric.boxL_apply (u : s.net.sect P.ρ) (p : X) : (M.boxL s u).1 p = M.box u.1 p := rfl

/-- The part of order one of the harmonic operator. -/
def Metric.drift : s.net.sect P.ρ →ₗ[ℝ] s.net.sect P.ρ := M.boxL s-s.net.Lap P.ρ

theorem Metric.lap_drift : s.net.Lap P.ρ+M.drift s = M.boxL s := by
  rw [Metric.drift]; exact add_sub_cancel (s.net.Lap P.ρ) (M.boxL s)

/-- The coefficients of the part of order one in a scaled chart. -/
def Metric.coef (q : X) (x : K.E) : E × (K.E →L[ℝ] E) →L[ℝ] E :=
  ∑ k, ((M.conn.val q (s.δ q • x) (bas K.E k)).comp
    (ContinuousLinearMap.apply ℝ E ((s.δ q)⁻¹ • re (K.a q (s.δ q • x)) (bas K.E k)))).comp
      (ContinuousLinearMap.snd ℝ E (K.E →L[ℝ] E))

theorem Metric.coef_smooth (q : X) : ContDiffOn ℝ ∞ (M.coef s q) (ball 0 4) := by
  have d : ContDiff ℝ ∞ fun x : K.E => s.δ q • x := contDiff_const_smul _
  have h₁ : ∀ k, ContDiffOn ℝ ∞ (fun x => M.conn.val q (s.δ q • x) (bas K.E k)) (ball 0 4) :=
    fun k => ((M.conn.smooth q).comp d.contDiffOn (s.maps _)).clm_apply contDiffOn_const
  have h₂ : ∀ k, ContDiffOn ℝ ∞ (fun x => (s.δ q)⁻¹ • re (K.a q (s.δ q • x)) (bas K.E k))
      (ball 0 4) := fun k => ((K.vec_smooth q (bas K.E k)).comp d.contDiffOn (s.maps _)).const_smul _
  have h₃ : ∀ k, ContDiffOn ℝ ∞ (fun x => (ContinuousLinearMap.apply ℝ E
      ((s.δ q)⁻¹ • re (K.a q (s.δ q • x)) (bas K.E k)) : (K.E →L[ℝ] E) →L[ℝ] E)) (ball 0 4) :=
    fun k => contDiffOn_clm_apply.mpr fun T => T.contDiff.comp_contDiffOn (h₂ k)
  change ContDiffOn ℝ ∞ (fun x => ∑ k, ((M.conn.val q (s.δ q • x) (bas K.E k)).comp
    (ContinuousLinearMap.apply ℝ E ((s.δ q)⁻¹ • re (K.a q (s.δ q • x)) (bas K.E k)))).comp
      (ContinuousLinearMap.snd ℝ E (K.E →L[ℝ] E))) (ball 0 4)
  exact ContDiffOn.sum fun k _ => ((h₁ k).clm_comp (h₃ k)).clm_comp contDiffOn_const

theorem Metric.drift_at (u : s.net.sect P.ρ) (q : X) (x : K.E)
    (hx : x ∈ ball (0 : K.E) 4) : (M.drift s u).1 (K.c q (s.δ q • x)) =
      M.coef s q x (u.1 (K.c q (s.δ q • x)),fderiv ℝ (fun z => u.1 (K.c q (s.δ q • z))) x) := by
  have hF := s.affine u
  have hy := s.maps q hx
  have δ0 := s.pos q
  have h₁ := box_at M hF q hy
  have h₂ := s.lap_normal hF.smooth q hy
  change M.box u.1 (K.c q (s.δ q • x))-s.net.lap u.1 (K.c q (s.δ q • x)) = _
  rw [← h₁,h₂,Finset.sum_add_distrib,lapl,tr₂]
  change ∑ k, hess (fun x => u.1 (K.c q x)) (s.δ q • x) (re (K.a q (s.δ q • x)) (bas K.E k))
    (bas K.E k)+_-∑ k, hess (fun x => u.1 (K.c q x)) (s.δ q • x)
      (re (K.a q (s.δ q • x)) (bas K.E k)) (bas K.E k) = _
  rw [add_sub_cancel_left,coef,sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = M.conn.val q (s.δ q • x) (bas K.E k) (fderiv ℝ (fun z => u.1 (K.c q (s.δ q • z))) x
    ((s.δ q)⁻¹ • re (K.a q (s.δ q • x)) (bas K.E k)))
  congr 1
  have d₁ : HasFDerivAt (fun x => u.1 (K.c q x)) (K.slope u.1 q (s.δ q • x)) (s.δ q • x) :=
    ((hF.smooth.at q hy).differentiableAt (by simp)).hasFDerivAt
  have d₂ : HasFDerivAt (fun z : K.E => s.δ q • z) (s.δ q • ContinuousLinearMap.id ℝ K.E) x :=
    (hasFDerivAt_id x).const_smul (s.δ q)
  have d₃ : HasFDerivAt (fun z => u.1 (K.c q (s.δ q • z))) _ x := d₁.comp x d₂
  rw [d₃.fderiv]
  change _ = K.slope u.1 q (s.δ q • x) (s.δ q • (s.δ q)⁻¹ • _)
  rw [smul_inv_smul₀ δ0.ne']

theorem Metric.drift_low : Low (M.drift s) :=
  low_of (L := fun i => M.coef s (s.centre i)) (fun i => M.coef_smooth s (s.centre i))
    fun u i x hx => M.drift_at s u (s.centre i) x hx

/-- The second derivatives of a flat metric. -/
theorem Metric.second (hM : M.Flat) (p : X) (v : E) :
    ∑ k, ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v,v⟫ =
      ∑ k, ⟪op (M.H p) (M.conn.val p 0 (bas K.E k) v),M.conn.val p 0 (bas K.E k) v⟫ := by
  have c0 : M.chart p 0 = M.H p := congrArg M.H (K.centre p)
  have f : op (∑ k, M.bend p (bas K.E k)) = 0 := by
    have h := M.flat_bend p
    rw [hM p,c0] at h
    refine ContinuousLinearMap.ext fun v => ?_
    have h' := congrArg (fun T : E →L[ℝ] E => op (M.H p) (T v)) h
    have r := Pos.right (M.pos p) (op (∑ k, M.bend p (bas K.E k)) v)
    refine r.symm.trans (h'.symm.trans ?_)
    exact map_zero _
  have b : ∀ k, ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) v,v⟫ =
      ⟪op (M.bend p (bas K.E k)) v,v⟫+
        ⟪op (M.H p) (M.conn.val p 0 (bas K.E k) v),M.conn.val p 0 (bas K.E k) v⟫ := fun k => by
    rw [Metric.bend,op_sub,inner_sub_left,blend_form,c0]
    have e : op (fderiv ℝ (M.chart p) 0 (bas K.E k)) v =
        op (M.H p) (M.conn.val p 0 (bas K.E k) v) := by rw [M.op_deriv]; rfl
    have c := real_inner_comm (op (M.H p) (M.conn.val p 0 (bas K.E k) v))
      (M.conn.val p 0 (bas K.E k) v)
    rw [e,Pos.left (M.pos p),c]; ring
  rw [Finset.sum_congr rfl fun k _ => b k,Finset.sum_add_distrib]
  have z : ∑ k, ⟪op (M.bend p (bas K.E k)) v,v⟫ = 0 := by
    have h := congrArg (fun T : E →L[ℝ] E => ⟪T v,v⟫) f
    rw [map_sum,sum_apply,sum_inner] at h
    exact h.trans (inner_zero_left _)
  rw [z,zero_add]

/-- The inequality at a point where the norm of a function is largest. -/
theorem Metric.at_max (hM : M.Flat) {u : X → E} (su : K.Smooth u) {p : X}
    (h : ∀ q, ⟪op (M.H q) (u q),u q⟫ ≤ ⟪op (M.H p) (u p),u p⟫) :
    ⟪op (M.H p) (M.box u p),u p⟫ ≤ 0 := by
  have h0 := centre_mem (K := K) p
  have cp := K.centre p
  have each : ∀ k, ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) (u p),u p⟫+
      4*⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p)),K.slope u p 0 (bas K.E k)⟫+
        2*⟪op (M.H p) (hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k)),u p⟫+
          2*⟪op (M.H p) (K.slope u p 0 (bas K.E k)),K.slope u p 0 (bas K.E k)⟫ ≤ 0 := fun k => by
    have t₁ := (twice_line (at_two isOpen_ball (M.smooth p) h0) (bas K.E k)).map (op (J := J))
    have t₂ := twice_line (at_two isOpen_ball (su p) h0) (bas K.E k)
    have m := (twice_max (twice_form t₁ t₂) (Eventually.of_forall fun t => by
      have := h (K.c p (0+t • bas K.E k))
      simp only [zero_smul,add_zero,cp]
      exact this)).2
    simp only [zero_smul,add_zero,cp] at m
    have o : op (fderiv ℝ (fun x => M.H (K.c p x)) 0 (bas K.E k)) = _ := M.op_deriv p (bas K.E k)
    rw [o] at m
    change ⟪op (hess (M.chart p) 0 (bas K.E k) (bas K.E k)) (u p)+
      (2 : ℝ) • op (M.H p) (M.conn.val p 0 (bas K.E k) (K.slope u p 0 (bas K.E k)))+
        op (M.H p) (hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k)),u p⟫+
      2*⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p))+op (M.H p) (K.slope u p 0 (bas K.E k)),
        K.slope u p 0 (bas K.E k)⟫+
      ⟪op (M.H p) (u p),hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k)⟫ ≤ 0 at m
    rw [inner_add_left,inner_add_left,inner_add_left,real_inner_smul_left,M.sa_centre,
      sa' (M.H p) (u p)] at m
    have e : ⟪op (M.H p) (K.slope u p 0 (bas K.E k)),M.conn.val p 0 (bas K.E k) (u p)⟫ =
      ⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p)),K.slope u p 0 (bas K.E k)⟫ := sa' _ _ _
    rw [e] at m
    linarith
  have sum := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => each k
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,M.second hM,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib] at sum
  rw [Metric.box,map_sum,sum_inner]
  have low : ∀ k, 2*⟪op (M.H p) (hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k)+
      M.conn.val p 0 (bas K.E k) (K.slope u p 0 (bas K.E k))),u p⟫ ≤
      ⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p)),M.conn.val p 0 (bas K.E k) (u p)⟫+
      4*⟪op (M.H p) (M.conn.val p 0 (bas K.E k) (u p)),K.slope u p 0 (bas K.E k)⟫+
        2*⟪op (M.H p) (hess (fun x => u (K.c p x)) 0 (bas K.E k) (bas K.E k)),u p⟫+
          2*⟪op (M.H p) (K.slope u p 0 (bas K.E k)),K.slope u p 0 (bas K.E k)⟫ := fun k => by
    set A := M.conn.val p 0 (bas K.E k) (u p)
    set B := K.slope u p 0 (bas K.E k)
    have n₁ := Pos.nonneg (M.pos p) (A+B)
    have n₂ := Pos.nonneg (M.pos p) B
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,sa' (M.H p) B A] at n₁
    rw [map_add,inner_add_left,M.sa_centre,sa' (M.H p) B A]
    linarith
  have t := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => low k).trans sum
  rw [← Finset.mul_sum] at t
  linarith

/-- The metric as a section of the net. -/
def Metric.toSect : s.net.sect P.twist := ⟨M.H,s.mem_sect.mpr ⟨M.smooth,M.equiv⟩⟩

/-- The bound in the supremum norm for the harmonic operator minus a constant. -/
theorem Metric.sup_bound (hM : M.Flat) : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ u : s.net.sect P.ρ,
    r*s.net.nm P.ρ 0 u ≤ C*s.net.nm P.ρ 0 ((M.boxL s+s.net.scal P.ρ (-r)) u) := by
  rcases isEmpty_or_nonempty s.net.ι with em | ne
  · refine ⟨0,le_rfl,fun r hr u => ?_⟩
    have : s.net.nm P.ρ 0 u ≤ 0 := nm_le le_rfl fun i => isEmptyElim i
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le this
  let H := M.toSect s
  obtain ⟨C,C0,low⟩ := exists_low (G := H) M.pos
  set A := s.net.nm P.twist 0 H
  have A0 : 0 ≤ A := apply_nonneg _ _
  refine ⟨1+C*A,by positivity,fun r hr u => ?_⟩
  set f := (M.boxL s+s.net.scal P.ρ (-r)) u with hf
  set F := s.net.nm P.ρ 0 f
  have F0 : 0 ≤ F := apply_nonneg _ _
  let φ : X → ℝ := fun p => ⟪op (M.H p) (u.1 p),u.1 p⟫
  have inv : ∀ (g : Γ) p, φ (g • p) = φ p := fun g p => by
    change ⟪op (M.H (g • p)) (u.1 (g • p)),u.1 (g • p)⟫ = _
    rw [u.2.2]; exact M.form_move g p _ _
  have cφ : ∀ i, ContinuousOn (fun x => φ (s.net.c i x)) (closedBall 0 1) := fun i =>
    (form_cont H i).comp (continuousOn_id.prodMk ((u.2.1 i).continuousOn.mono
      (closedBall_subset_ball (by norm_num)))) fun x hx =>
        ⟨closedBall_subset_ball (by norm_num) hx,mem_univ _⟩
  obtain ⟨i,x,hx1,mx⟩ := exists_max inv cφ
  have hx2 : x ∈ closedBall (0 : K.E) 2 := closedBall_subset_closedBall (by norm_num) hx1
  set p := s.net.c i x with hp
  have key := M.at_max hM (s.affine u).smooth (p := p) mx
  have e : M.box u.1 p = f.1 p+r • u.1 p := by
    change _ = (M.box u.1 p+(-r) • u.1 p)+r • u.1 p
    rw [neg_smul,neg_add_cancel_right]
  rw [e,map_add,map_smul,inner_add_left,real_inner_smul_left] at key
  -- the largest value
  set U := ⟪op (M.H p) (u.1 p),u.1 p⟫ with hU
  set G := ⟪op (M.H p) (f.1 p),f.1 p⟫
  have U0 : 0 ≤ U := Pos.nonneg (M.pos p) _
  have q := Pos.nonneg (M.pos p) (f.1 p+r • u.1 p)
  rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    sa' (M.H p) (u.1 p) (f.1 p)] at q
  have h₁ : r^2*U ≤ G := by
    change 0 ≤ G+r*⟪op (M.H p) (f.1 p),u.1 p⟫+(r*⟪op (M.H p) (f.1 p),u.1 p⟫+r*(r*U)) at q
    have k := mul_le_mul_of_nonneg_left key hr.le
    rw [mul_zero,mul_add] at k
    nlinarith
  have h₂ : G ≤ A*F^2 := by
    refine (le_abs_self _).trans ((form_le _ _).trans ?_)
    have a := (nm_spec H 0 i).point hx2
    have b := (nm_spec f 0 i).point hx2
    exact mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) b 2) (by positivity) A0
  have all : ∀ j, ∀ y ∈ closedBall (0 : K.E) 2, r*‖u.1 (s.net.c j y)‖ ≤ (1+C*A)*F := by
    intro j y hy
    have l₁ := low j y hy (u.1 (s.net.c j y))
    have l₂ : ⟪op (M.H (s.net.c j y)) (u.1 (s.net.c j y)),u.1 (s.net.c j y)⟫ ≤ U := mx _
    have l₃ := l₁.trans (mul_le_mul_of_nonneg_left l₂ C0.le)
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have CA : 0 ≤ C*A := by positivity
    calc (r*‖u.1 (s.net.c j y)‖)^2 = r^2*‖u.1 (s.net.c j y)‖^2 := by ring
      _ ≤ r^2*(C*U) := by gcongr
      _ = C*(r^2*U) := by ring
      _ ≤ C*(A*F^2) := by have := h₁.trans h₂; gcongr
      _ = (C*A)*F^2 := by ring
      _ ≤ (1+C*A)^2*F^2 := by
          have : C*A ≤ (1+C*A)^2 := by nlinarith
          gcongr
      _ = _ := by ring
  have : s.net.nm P.ρ 0 u ≤ (1+C*A)*F/r := nm_le (by positivity) fun j => below_zero.mpr
    fun y hy => by rw [le_div_iff₀ hr,mul_comm]; exact all j y hy
  rw [le_div_iff₀ hr,mul_comm] at this
  exact this

/-- The harmonic operator minus a positive constant is surjective. -/
theorem Metric.surj (hM : M.Flat) {ε : ℝ} (hε : 0 < ε) :
    Function.Surjective (M.boxL s+s.net.scal P.ρ (-ε)) := by
  obtain ⟨C,C0,hC⟩ := M.sup_bound s hM
  have split : ∀ t, s.net.Lap P.ρ+(M.drift s+s.net.scal P.ρ (-ε)+s.net.scal P.ρ (-t)) =
      M.boxL s+s.net.scal P.ρ (-(ε+t)) := fun t => by
    rw [← M.lap_drift s]; simp only [scal]; module
  have h := linear (resolvent s.solver P.ρ) ((M.drift_low s).add (low_scalar (-ε))) (c := C/ε)
    fun t ht u => by
      rw [split,div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm]
      refine le_trans ?_ (hC (ε+t) (by linarith) u)
      exact mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
  rwa [← add_assoc,M.lap_drift] at h
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
