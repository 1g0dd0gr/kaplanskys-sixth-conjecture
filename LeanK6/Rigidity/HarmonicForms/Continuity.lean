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

public import LeanK6.Rigidity.HarmonicForms.Compare
public import LeanK6.Rigidity.HarmonicForms.Quotient

@[expose] public section

set_option autoImplicit false

/-! §4.1. The continuity method: the equation with the two positive terms
has a solution for every positive parameter. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W} {P : Pair Γ J}

/-- The tension is bounded by the metric. -/
def Tense (H : N.sect P.twist) (F : ℝ) : Prop :=
  ∃ hH : ∀ p, H.1 p ∈ Pos J, ∀ p w, |⟪op ((tension H hH).1 p) w,w⟫| ≤ F*⟪op (H.1 p) w,w⟫

/-- Two metrics are comparable. -/
def Close (M H : N.sect P.twist) (l : ℝ) : Prop := ∀ p w,
  ⟪op (H.1 p) w,w⟫ ≤ Real.exp l*⟪op (M.1 p) w,w⟫ ∧ ⟪op (M.1 p) w,w⟫ ≤ Real.exp l*⟪op (H.1 p) w,w⟫

theorem Tense.tame {H : N.sect P.twist} {F : ℝ} (h : Tense H F) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) : Tame (inChart H i) x (N.a i x) (F/N.κ i) := by
  obtain ⟨hH,b⟩ := h
  intro κ _ ξ hξ v
  have e := tension_form (i := i) hH hx hξ v
  have k := N.pos i
  have b' := b (N.c i x) v
  rw [e,abs_mul,abs_of_pos k] at b'
  rw [div_mul_eq_mul_div,le_div_iff₀ k,mul_comm]
  exact b'

/-- The quotients of a fixed metric at the points of a chart. -/
theorem exists_quot {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ D, 0 ≤ D ∧
    ∀ i, ∀ x ∈ closedBall (0 : W) 3, ∀ y ∈ closedBall (0 : W) 3, ∀ v : E, v ≠ 0 →
      quot (inChart M i) x y v ≤ D := by
  have s3 : closedBall (0 : W) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have each : ∀ i, ∃ D, ∀ x ∈ closedBall (0 : W) 3, ∀ y ∈ closedBall (0 : W) 3, ∀ v : E, v ≠ 0 →
      quot (inChart M i) x y v ≤ D := fun i => by
    have c := quot_cont (h := inChart M i) (U := ball 0 4) (M.2.1 i).continuousOn fun x _ => hM _
    have k : IsCompact ((closedBall (0 : W) 3 ×ˢ closedBall (0 : W) 3) ×ˢ sphere (0 : E) 1) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
    obtain ⟨D,hD⟩ := (k.image_of_continuousOn (c.mono
      (prod_mono (prod_mono s3 s3) subset_rfl))).bddAbove
    refine ⟨D,fun x hx y hy v v0 => ?_⟩
    have pv : 0 < ‖v‖ := norm_pos_iff.mpr v0
    rw [← quot_smul (U := ball 0 4) (fun x _ => hM _) (s3 hx) (s3 hy) v0 (inv_ne_zero pv.ne')]
    exact hD ⟨((x,y),‖v‖⁻¹ • v),⟨⟨hx,hy⟩,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pv.ne'])⟩,rfl⟩
  choose D hD using each
  refine ⟨∑ i, |D i|,Finset.sum_nonneg fun i _ => abs_nonneg _,fun i x hx y hy v v0 => ?_⟩
  exact ((hD i x hx y hy v v0).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (D i)) (Finset.mem_univ i))

/-- The values of a metric at nearby points of a chart. -/
theorem spread_bound {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ r C, 0 < r ∧ r ≤ 1/2 ∧
    0 ≤ C ∧ ∀ (H : N.sect P.twist) (F l : ℝ), 0 ≤ F → 0 ≤ l → Tense H F → Close M H l →
      ∀ i, ∀ y ∈ closedBall (0 : W) 2, ∀ x ∈ closedBall y r, ∀ w,
        ⟪op (H.1 (N.c i x)) w,w⟫ ≤ Real.exp (C*(1+F+l)*‖x-y‖)*⟪op (H.1 (N.c i y)) w,w⟫ := by
  obtain ⟨D,D0,hD⟩ := exists_quot hM
  rcases isEmpty_or_nonempty N.ι with em | ne
  · exact ⟨1/2,0,by norm_num,le_rfl,le_rfl,fun _ _ _ _ _ _ _ i => isEmptyElim i⟩
  have Λ0 : 0 ≤ N.Λ := (N.mild ne.some).nonneg
  set n : ℝ := (finrank ℝ W : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set r := 1/(6*N.Λ*n+2) with hr
  have d0 : 0 < 6*N.Λ*n+2 := by positivity
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [show 0 ≤ 6*N.Λ*n by positivity])
  have small : 6*N.Λ*n*r ≤ 1 := by
    rw [hr,mul_one_div,div_le_one d0]; linarith
  have K0 : ∀ i, 0 < N.κ i := N.pos
  set S := ∑ i, 1/N.κ i with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (K0 i)).le
  refine ⟨r,4*r*S+(40*n+4)*(2+D)/r,r0,r1,by positivity,fun H F l F0 l0 hT hc i y hy x hx w => ?_⟩
  rcases degenerate E N with ⟨_,_⟩ | z
  swap
  · rw [z (N.c i x) w]; simp
  have hH := hT.choose
  have s3 : closedBall y r ⊆ closedBall (0 : W) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [mem_closedBall_iff_norm] at hz
    calc ‖z‖ = ‖(z-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-y‖+‖y‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  have s4 : closedBall y r ⊆ ball (0 : W) 4 := s3.trans (closedBall_subset_ball (by norm_num))
  have ql : ∀ x ∈ closedBall y r, ∀ z ∈ closedBall y r, ∀ v : E, v ≠ 0 →
      quot (inChart H i) x z v ≤ 2*l+D := fun x hx z hz v v0 => by
    have h₁ := hD i x (s3 hx) z (s3 hz) v v0
    have p₁ := hM (N.c i x) v v0
    have p₂ := hM (N.c i z) v v0
    have q₁ := hH (N.c i x) v v0
    have q₂ := hH (N.c i z) v v0
    have l₁ := Real.log_le_log q₁ (hc (N.c i x) v).1
    have l₂ := Real.log_le_log p₂ (hc (N.c i z) v).2
    rw [Real.log_mul (Real.exp_pos _).ne' p₁.ne',Real.log_exp] at l₁
    rw [Real.log_mul (Real.exp_pos _).ne' q₂.ne',Real.log_exp] at l₂
    change Real.log _-Real.log _ ≤ D at h₁
    change Real.log _-Real.log _ ≤ _
    linarith
  have main := quotient_bound (h := inChart H i) (U := ball 0 4) isOpen_ball (H.2.1 i)
    (fun x _ => hH _) (a := N.a i) (div_nonneg F0 (K0 i).le) (by positivity : 0 ≤ 2*l+D)
    (fun x hx => hT.tame i hx) r0 s4 ((N.mild i).calm s3 small) ql hx w
  refine main.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (Pos.nonneg (hH _) w))
  have b₁ : 1/N.κ i ≤ S := Finset.single_le_sum (f := fun i => 1/N.κ i)
    (fun i _ => (one_div_pos.mpr (K0 i)).le) (Finset.mem_univ i)
  have b₂ : 4*r*(F/N.κ i) ≤ 4*r*S*F := by
    calc 4*r*(F/N.κ i) = 4*r*F*(1/N.κ i) := by ring
      _ ≤ 4*r*F*S := by gcongr
      _ = _ := by ring
  have b₃ : (40*n+4)*(2*l+D)/r ≤ (40*n+4)*(2+D)/r*(1+l) := by
    calc (40*n+4)*(2*l+D)/r ≤ (40*n+4)*((2+D)*(1+l))/r := by
          have : 2*l+D ≤ (2+D)*(1+l) := by nlinarith
          gcongr
      _ = _ := by ring
  have b₄ : 0 ≤ (40*n+4)*(2+D)/r := by positivity
  have b₅ : 0 ≤ 4*r*S := by positivity
  nlinarith

/-- The gradient estimate. -/
theorem gradient_bound {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ C, 0 ≤ C ∧
    ∀ (H : N.sect P.twist) (F l : ℝ), 0 ≤ F → 0 ≤ l → Tense H F → Close M H l →
      ∀ i, ∀ x ∈ closedBall (0 : W) 2, ∀ ζ w, |⟪op (fderiv ℝ (inChart H i) x ζ) w,w⟫| ≤
        C*(1+F+l)*‖ζ‖*⟪op (H.1 (N.c i x)) w,w⟫ := by
  obtain ⟨r,C,r0,-,C0,h⟩ := spread_bound hM
  refine ⟨C,C0,fun H F l F0 l0 hT hc i x hx ζ w => ?_⟩
  exact quotient_deriv (h := inChart H i) r0
    ((smooth_at isOpen_ball (H.2.1 i) (two_sub hx) 1).differentiableAt (by simp))
      (fun z hz w => h H F l F0 l0 hT hc i x hx z hz w) ζ w

/-- A compact set of metrics with their first derivatives. -/
def slab (c C G : ℝ) : Set (Form J × (W →L[ℝ] Form J)) :=
  {z | (∀ w, c*‖w‖^2 ≤ ⟪op z.1 w,w⟫) ∧ ‖z.1‖ ≤ C ∧ ‖z.2‖ ≤ G}

theorem slab_compact (c C G : ℝ) : IsCompact (slab c C G : Set (Form J × (W →L[ℝ] Form J))) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : (slab c C G : Set (Form J × (W →L[ℝ] Form J))) =
        (⋂ w : E, {z | c*‖w‖^2 ≤ ⟪op z.1 w,w⟫}) ∩ ({z | ‖z.1‖ ≤ C} ∩ {z | ‖z.2‖ ≤ G}) := by
      ext z; simp [slab]
    rw [e]
    refine (isClosed_iInter fun w => isClosed_le continuous_const ?_).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))
    exact ((op.continuous.comp continuous_fst).clm_apply continuous_const).inner continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Form J × (W →L[ℝ] Form J)))
      (r := max C G)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact max_le_max hz.2.1 hz.2.2

theorem slab_range (Q : N.Force P) {c : ℝ} (c0 : 0 < c) (C G : ℝ) : Q.semi.Range (slab c C G) :=
  ⟨slab_compact c C G,fun z hz => ⟨fun w w0 => lt_of_lt_of_le (by
    have := norm_pos_iff.mpr w0; positivity) (hz.1 w),mem_univ _⟩⟩

/-- Metrics with bounded tension, comparable with a fixed metric. -/
theorem within_slab {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) {F l : ℝ} (F0 : 0 ≤ F)
    (l0 : 0 ≤ l) : ∃ c C G, 0 < c ∧ ∀ H : N.sect P.twist, Tense H F → Close M H l →
      Within (slab c C G) H := by
  obtain ⟨C₁,C₁0,h₁⟩ := exists_low hM
  obtain ⟨C₂,C₂0,h₂⟩ := gradient_bound hM
  set A := N.nm P.twist 0 M
  have A0 : 0 ≤ A := apply_nonneg _ _
  set L := Real.exp l
  have L0 : 0 < L := Real.exp_pos l
  refine ⟨1/(C₁*L),L*A,C₂*(1+F+l)*(L*A),by positivity,fun H hT hc i x hx => ?_⟩
  have up : ∀ w, ⟪op (H.1 (N.c i x)) w,w⟫ ≤ L*A*‖w‖^2 := fun w => by
    refine (hc (N.c i x) w).1.trans ?_
    have a := (le_abs_self _).trans (form_le (M.1 (N.c i x)) w)
    have b : ‖M.1 (N.c i x)‖ ≤ A := (nm_spec M 0 i).point hx
    calc L*⟪op (M.1 (N.c i x)) w,w⟫ ≤ L*(A*‖w‖^2) := by gcongr; exact a.trans (by gcongr)
      _ = _ := by ring
  have hH := hT.choose
  refine ⟨fun w => ?_,norm_le (by positivity) fun w => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_⟩
  · change _ ≤ ⟪op (H.1 (N.c i x)) w,w⟫
    have a := (h₁ i x hx w).trans (mul_le_mul_of_nonneg_left (hc (N.c i x) w).2 C₁0.le)
    rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  · change |⟪op (H.1 (N.c i x)) w,w⟫| ≤ _
    rw [abs_of_nonneg (Pos.nonneg (hH _) w)]; exact up w
  · refine norm_le (by positivity) fun w => (h₂ H F l F0 l0 hT hc i x hx ζ w).trans ?_
    calc _ ≤ C₂*(1+F+l)*‖ζ‖*(L*A*‖w‖^2) := by gcongr; exact up w
      _ = _ := by ring

namespace Force

/-- The tension of the solutions is bounded by the solutions. -/
theorem tense (Q : N.Force P) {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ F, 0 < F ∧
    ∀ t, 0 < t → t ≤ 1 → ∀ H, Q.Sol t H → Tense H F := by
  obtain ⟨C₁,C₁0,h₁⟩ := exists_le (invS_pos hM) Q.A
  obtain ⟨C₂,C₂0,h₂⟩ := Q.flip.lower (invS_pos hM)
  obtain ⟨C₃,C₃0,h₃⟩ := exists_le hM Q.B
  obtain ⟨C₄,C₄0,h₄⟩ := Q.lower hM
  refine ⟨C₁*C₂+C₃*C₄,by positivity,fun t t0 t1 H h => ⟨h.pos,fun p w => ?_⟩⟩
  have e : op ((tension H h.pos).1 p) w = t • (op (sand (H.1 p) (Q.A.1 p)) w-op (Q.B.1 p) w) :=
    congrArg (fun s : N.sect P.twist => op (s.1 p) w) ((sol_iff h.pos).mp h)
  rw [e,real_inner_smul_left,inner_sub_left,sand_form]
  have b₁ := h₁ p (op (H.1 p) w)
  have b₂ := h₂ t t0 t1 _ h.flip p (op (H.1 p) w)
  change _ ≤ C₂*⟪op (inv (H.1 p)) (op (H.1 p) w),op (H.1 p) w⟫ at b₂
  rw [Pos.left (h.pos p),real_inner_comm (op (H.1 p) w) w] at b₂
  have b₃ := h₃ p w
  have b₄ := h₄ t t0 t1 H h p w
  have a0 := Pos.nonneg (Q.posA p) (op (H.1 p) w)
  have c0 := Pos.nonneg (Q.posB p) w
  have h0 := Pos.nonneg (h.pos p) w
  set a := ⟪op (Q.A.1 p) (op (H.1 p) w),op (H.1 p) w⟫
  set b := ⟪op (Q.B.1 p) w,w⟫
  set c := ⟪op (H.1 p) w,w⟫
  have u₁ : t*a ≤ C₁*C₂*c := by
    calc t*a ≤ t*(C₁*⟪op ((invS M hM).1 p) (op (H.1 p) w),op (H.1 p) w⟫) := by gcongr
      _ = C₁*(t*⟪op ((invS M hM).1 p) (op (H.1 p) w),op (H.1 p) w⟫) := by ring
      _ ≤ C₁*(C₂*c) := by gcongr
      _ = _ := by ring
  have u₂ : t*b ≤ C₃*C₄*c := by
    calc t*b ≤ t*(C₃*⟪op (M.1 p) w,w⟫) := by gcongr
      _ = C₃*(t*⟪op (M.1 p) w,w⟫) := by ring
      _ ≤ C₃*(C₄*c) := by gcongr
      _ = _ := by ring
  have p₁ : 0 ≤ t*a := by positivity
  have p₂ : 0 ≤ t*b := by positivity
  rw [mul_sub,add_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The solutions are comparable, for parameters bounded below. -/
theorem close (Q : N.Force P) {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ C, 0 < C ∧
    ∀ t, 0 < t → t ≤ 1 → ∀ H, Q.Sol t H → Close M H (C-Real.log t) := by
  obtain ⟨C₁,C₁0,h₁⟩ := Q.upper hM
  obtain ⟨C₂,C₂0,h₂⟩ := Q.lower hM
  refine ⟨C₁+C₂,by positivity,fun t t0 t1 H h p w => ?_⟩
  have e : Real.exp (C₁+C₂-Real.log t) = Real.exp (C₁+C₂)/t := by
    rw [Real.exp_sub,Real.exp_log t0]
  have g : C₁+C₂ ≤ Real.exp (C₁+C₂) := by linarith [Real.add_one_le_exp (C₁+C₂)]
  have m0 := Pos.nonneg (hM p) w
  have h0 := Pos.nonneg (h.pos p) w
  rw [e,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ t0,le_div_iff₀ t0]
  constructor
  · calc _ = t*⟪op (H.1 p) w,w⟫ := mul_comm _ _
      _ ≤ C₁*⟪op (M.1 p) w,w⟫ := h₁ t t0 t1 H h p w
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) m0
  · calc _ = t*⟪op (M.1 p) w,w⟫ := mul_comm _ _
      _ ≤ C₂*⟪op (H.1 p) w,w⟫ := h₂ t t0 t1 H h p w
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h0

theorem Sol.persist {Q : N.Force P} (R : N.Resolvent P.twist) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1)
    {H : N.sect P.twist} (h : Q.Sol t H) :
    ∃ δ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s-t| ≤ δ → ∃ H', Q.Sol s H' := by
  obtain ⟨c,hc⟩ := h.linear_bound t0
  obtain ⟨δ,δ0,hδ⟩ := Semi.step (S := Q.semi) R ⟨t0.le,t1⟩ h.pos h.eq (c := c) hc
  exact ⟨δ,δ0,fun s hs d => by
    obtain ⟨v,hv,e⟩ := hδ s hs d
    exact ⟨v,hv,e⟩⟩

/-- The continuity method: a solution for the parameter one gives solutions
for all positive parameters. -/
theorem continuity (Q : N.Force P) (R : N.Resolvent P.twist) {H₁ : N.sect P.twist}
    (h₁ : Q.Sol 1 H₁) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) : ∃ H, Q.Sol t H := by
  have hM := h₁.pos
  obtain ⟨F,F0,hF⟩ := Q.tense hM
  obtain ⟨C,C0,hC⟩ := Q.close hM
  have l0 : 0 ≤ C-Real.log t := by linarith [Real.log_nonpos t0.le t1]
  obtain ⟨c,C',G,c0,hs⟩ := within_slab hM F0.le l0
  have rg := slab_range Q c0 C' G
  have mono : ∀ s, t ≤ s → s ≤ 1 → ∀ H, Q.Sol s H → Within (slab c C' G) H := fun s ts s1 H h => by
    refine hs H (hF s (t0.trans_le ts) s1 H h) fun p w => ?_
    have := hC s (t0.trans_le ts) s1 H h p w
    have e : Real.exp (C-Real.log s) ≤ Real.exp (C-Real.log t) :=
      Real.exp_le_exp.mpr (by linarith [Real.log_le_log t0 ts])
    exact ⟨this.1.trans (mul_le_mul_of_nonneg_right e (Pos.nonneg (hM p) w)),
      this.2.trans (mul_le_mul_of_nonneg_right e (Pos.nonneg (h.pos p) w))⟩
  let T : Set ℝ := {s | s ∈ Icc t 1 ∧ ∃ H, Q.Sol s H}
  have sub : T ⊆ Icc t 1 := fun s hs => hs.1
  -- the set of solvable parameters is closed
  have cl : IsClosed T := by
    refine isSeqClosed_iff_isClosed.mp fun s s' hs lim => ?_
    have s'm : s' ∈ Icc t 1 := isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall fun m => (hs m).1)
    choose H hH using fun m => (hs m).2
    let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
    have at' : (𝒰 : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
    obtain ⟨v,wv,ev,-⟩ := rg.limit 𝒰 (fun m => ⟨t0.le.trans (hs m).1.1,(hs m).1.2⟩)
      (lim.mono_left at') (fun m => mono _ (hs m).1.1 (hs m).1.2 _ (hH m)) fun m => (hH m).eq
    exact ⟨s'm,v,rg.mem wv,ev⟩
  -- the least solvable parameter
  have ne : T.Nonempty := ⟨1,⟨t1,le_rfl⟩,H₁,h₁⟩
  have bb : BddBelow T := ⟨t,fun s hs => hs.1.1⟩
  obtain ⟨⟨sl,s1⟩,H,hH⟩ := cl.csInf_mem ne bb
  set s := sInf T with hsd
  rcases sl.eq_or_lt with e | lt
  · rw [← e] at hH; exact ⟨H,hH⟩
  obtain ⟨δ,δ0,hδ⟩ := hH.persist R (t0.trans lt) s1
  exfalso
  set s' := max t (s-δ)
  have ls : s' < s := max_lt lt (by linarith)
  have ts : t ≤ s' := le_max_left _ _
  have sol := hδ s' ⟨t0.le.trans ts,ls.le.trans s1⟩ (by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ls)]
    linarith [le_max_right t (s-δ)])
  exact absurd (csInf_le bb (show s' ∈ T from ⟨⟨ts,ls.le.trans s1⟩,sol⟩)) (not_le.mpr ls)

end Force

/-- Every metric solves the equation at the parameter one, for suitable terms. -/
theorem exists_force {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) : ∃ Q : N.Force P, Q.Sol 1 H := by
  obtain ⟨C₁,C₁0,h₁⟩ := exists_le hH (tension H hH)
  obtain ⟨C₂,C₂0,h₂⟩ := exists_le hH (-tension H hH)
  have h₂' : ∀ p w, -⟪op ((tension H hH).1 p) w,w⟫ ≤ C₂*⟪op (H.1 p) w,w⟫ := fun p w => by
    rw [← inner_neg_left]; exact h₂ p w
  set c := C₁+C₂+1
  let U : N.sect P.twist := c • H+(1/2 : ℝ) • tension H hH
  let B : N.sect P.twist := c • H-(1/2 : ℝ) • tension H hH
  have Uf : ∀ p w, ⟪op (U.1 p) w,w⟫ =
      c*⟪op (H.1 p) w,w⟫+1/2*⟪op ((tension H hH).1 p) w,w⟫ := fun p w => by
    change ⟪c • op (H.1 p) w+(1/2 : ℝ) • op ((tension H hH).1 p) w,w⟫ = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have Bf : ∀ p w, ⟪op (B.1 p) w,w⟫ =
      c*⟪op (H.1 p) w,w⟫-1/2*⟪op ((tension H hH).1 p) w,w⟫ := fun p w => by
    change ⟪c • op (H.1 p) w-(1/2 : ℝ) • op ((tension H hH).1 p) w,w⟫ = _
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have pU : ∀ p, U.1 p ∈ Pos J := fun p w w0 => by
    rw [Uf]
    have := hH p w w0
    have := h₂' p w
    nlinarith
  have pB : ∀ p, B.1 p ∈ Pos J := fun p w w0 => by
    rw [Bf]
    have := hH p w w0
    have := h₁ p w
    nlinarith
  let A : N.sect P.flip.twist := sandS (invS H hH) U
  have pA : ∀ p, A.1 p ∈ Pos J := fun p w w0 => by
    change 0 < ⟪op (sand (inv (H.1 p)) (U.1 p)) w,w⟫
    rw [sand_form]
    refine pU p _ fun e => w0 ?_
    rw [← Pos.right (hH p) w,e,map_zero]
  refine ⟨⟨A,B,pA,pB⟩,(Force.sol_iff hH).mpr (Subtype.ext (funext fun p => op_injective
    (ContinuousLinearMap.ext fun w => ?_)))⟩
  have l := Pos.right (hH p)
  have l' := Pos.left (hH p)
  change op ((tension H hH).1 p) w = (1 : ℝ) • (op (H.1 p) (op (inv (H.1 p)) (op (U.1 p)
    (op (inv (H.1 p)) (op (H.1 p) w))))-op (B.1 p) w)
  rw [l,l']
  change _ = (1 : ℝ) • ((c • op (H.1 p) w+(1/2 : ℝ) • op ((tension H hH).1 p) w)-
    (c • op (H.1 p) w-(1/2 : ℝ) • op ((tension H hH).1 p) w))
  module

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
