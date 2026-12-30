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

public import LeanK6.Rigidity.HarmonicForms.Equation

@[expose] public section

set_option autoImplicit false

/-! §4.1. Comparison of equivariant forms by the maximum principle: bounds
for the metrics which solve the equation of the continuity method, and a
bound for the linearized equation. -/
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

theorem form_cont (G : N.sect P.twist) (i : N.ι) :
    ContinuousOn (fun z : W × E => ⟪op (G.1 (N.c i z.1)) z.2,z.2⟫) (ball 0 4 ×ˢ univ) := by
  have h : ContinuousOn (fun z : W × E => op (G.1 (N.c i z.1))) (ball 0 4 ×ˢ univ) :=
    op.continuous.comp_continuousOn ((G.2.1 i).continuousOn.comp continuousOn_fst fun z hz => hz.1)
  exact ContinuousOn.inner (𝕜 := ℝ) (h.clm_apply continuousOn_snd) continuousOn_snd

theorem move_form (G : N.sect P.twist) (g : Γ) (p : X) (w : E) :
    ⟪op (G.1 (g • p)) w,w⟫ = ⟪op (G.1 p) (P.ρ g⁻¹ w),P.ρ g⁻¹ w⟫ := by rw [G.2.2,P.twist_form]

variable (N E) in
theorem degenerate : (Nonempty N.ι ∧ Nontrivial E) ∨ ∀ (_ : X) (w : E), w = 0 := by
  rcases isEmpty_or_nonempty N.ι with e | n
  · exact Or.inr fun p => by obtain ⟨-,i,-⟩ := N.cover p; exact isEmptyElim i
  rcases subsingleton_or_nontrivial E with s | t
  · exact Or.inr fun _ w => Subsingleton.elim _ _
  · exact Or.inl ⟨n,t⟩

/-- The largest quotient of two forms is attained. -/
theorem top [Nonempty N.ι] [Nontrivial E] {G₁ : N.sect P.twist} (h₁ : ∀ p, G₁.1 p ∈ Pos J)
    (G₂ : N.sect P.twist) : ∃ μ i, ∃ x ∈ closedBall (0 : W) 1, ∃ v : E, v ≠ 0 ∧
      ⟪op (G₂.1 (N.c i x)) v,v⟫ = μ*⟪op (G₁.1 (N.c i x)) v,v⟫ ∧
        ∀ p w, ⟪op (G₂.1 p) w,w⟫ ≤ μ*⟪op (G₁.1 p) w,w⟫ := by
  set A : Set (W × E) := closedBall 0 1 ×ˢ sphere 0 1
  have cA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have nA : A.Nonempty := by
    obtain ⟨v,hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).mpr zero_le_one
    exact ⟨(0,v),mem_closedBall_self zero_le_one,hv⟩
  have sub : A ⊆ ball 0 4 ×ˢ univ := fun z hz =>
    ⟨closedBall_subset_ball (by norm_num) hz.1,mem_univ _⟩
  have unit : ∀ z ∈ A, z.2 ≠ 0 := fun z hz => by
    have : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    exact norm_ne_zero_iff.mp (by rw [this]; exact one_ne_zero)
  have pos : ∀ i, ∀ z ∈ A, 0 < ⟪op (G₁.1 (N.c i z.1)) z.2,z.2⟫ := fun i z hz => h₁ _ _ (unit z hz)
  choose z hz mz using fun i => cA.exists_isMaxOn nA (((form_cont G₂ i).mono sub).div
    ((form_cont G₁ i).mono sub) fun z hz => (pos i z hz).ne')
  obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ⟪op (G₂.1 (N.c i (z i).1)) (z i).2,(z i).2⟫/
      ⟪op (G₁.1 (N.c i (z i).1)) (z i).2,(z i).2⟫) Finset.univ_nonempty
  refine ⟨_,i,(z i).1,(hz i).1,(z i).2,unit _ (hz i),
    (div_mul_cancel₀ _ (pos i _ (hz i)).ne').symm,fun p w => ?_⟩
  obtain ⟨g,j,y,hy,rfl⟩ := N.cover p
  rw [move_form,move_form]
  set u := P.ρ g⁻¹ w
  rcases eq_or_ne u 0 with u0 | u0
  · rw [u0]; simp
  have pu : 0 < ‖u‖ := norm_pos_iff.mpr u0
  have mem : (y,‖u‖⁻¹ • u) ∈ A := ⟨ball_subset_closedBall hy,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pu.ne'])⟩
  have m := (mz j mem).trans (hi j (Finset.mem_univ j))
  have q := (div_le_iff₀ (pos j _ mem)).mp m
  change ⟪op (G₂.1 (N.c j y)) (‖u‖⁻¹ • u),‖u‖⁻¹ • u⟫ ≤
    _*⟪op (G₁.1 (N.c j y)) (‖u‖⁻¹ • u),‖u‖⁻¹ • u⟫ at q
  rw [form_smul,form_smul,mul_left_comm] at q
  exact le_of_mul_le_mul_left q (by positivity)

/-- Every form is bounded by a multiple of a metric. -/
theorem exists_le {G₁ : N.sect P.twist} (h₁ : ∀ p, G₁.1 p ∈ Pos J) (G₂ : N.sect P.twist) :
    ∃ C, 0 < C ∧ ∀ p w, ⟪op (G₂.1 p) w,w⟫ ≤ C*⟪op (G₁.1 p) w,w⟫ := by
  rcases degenerate E N with ⟨_,_⟩ | z
  · obtain ⟨μ,-,-,-,-,-,-,h⟩ := top h₁ G₂
    refine ⟨|μ|+1,by positivity,fun p w => (h p w).trans ?_⟩
    have := le_abs_self μ
    exact mul_le_mul_of_nonneg_right (by linarith) (Pos.nonneg (h₁ p) w)
  · exact ⟨1,one_pos,fun p w => by rw [z p w]; simp⟩

/-- A metric is bounded below in the charts. -/
theorem exists_low {G : N.sect P.twist} (h : ∀ p, G.1 p ∈ Pos J) : ∃ C, 0 < C ∧
    ∀ i, ∀ x ∈ closedBall (0 : W) 2, ∀ w, ‖w‖^2 ≤ C*⟪op (G.1 (N.c i x)) w,w⟫ := by
  set A : Set (W × E) := closedBall 0 2 ×ˢ sphere 0 1
  have cA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have sub : A ⊆ ball 0 4 ×ˢ univ := fun z hz => ⟨two_sub hz.1,mem_univ _⟩
  have pos : ∀ i, ∀ z ∈ A, 0 < ⟪op (G.1 (N.c i z.1)) z.2,z.2⟫ := fun i z hz => h _ _ (by
    have : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    exact norm_ne_zero_iff.mp (by rw [this]; exact one_ne_zero))
  have each : ∀ i, ∃ C, 0 < C ∧ ∀ z ∈ A, 1 ≤ C*⟪op (G.1 (N.c i z.1)) z.2,z.2⟫ := fun i => by
    rcases A.eq_empty_or_nonempty with e | nA
    · exact ⟨1,one_pos,fun z hz => by rw [e] at hz; exact hz.elim⟩
    obtain ⟨z,hz,mz⟩ := cA.exists_isMinOn nA ((form_cont G i).mono sub)
    have p := pos i z hz
    refine ⟨_,inv_pos.mpr p,fun y hy => ?_⟩
    rw [inv_mul_eq_div,one_le_div p]
    exact mz hy
  choose C C0 hC using each
  refine ⟨∑ i, C i+1,by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (C0 i).le
                        linarith,fun i x hx w => ?_⟩
  rcases eq_or_ne w 0 with rfl | w0
  · simp
  have pw : 0 < ‖w‖ := norm_pos_iff.mpr w0
  have m := hC i (x,‖w‖⁻¹ • w) ⟨hx,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ pw.ne'])⟩
  change 1 ≤ C i*⟪op (G.1 (N.c i x)) (‖w‖⁻¹ • w),‖w‖⁻¹ • w⟫ at m
  rw [form_smul,inv_pow,mul_left_comm,inv_mul_eq_div,one_le_div (by positivity)] at m
  refine m.trans (mul_le_mul_of_nonneg_right ?_ (Pos.nonneg (h _) w))
  have := Finset.single_le_sum (fun i _ => (C0 i).le) (Finset.mem_univ i)
  linarith

/-- The second order condition at a zero of a form without negative values. -/
theorem touch {G : N.sect P.twist} (hG : ∀ p w, 0 ≤ ⟪op (G.1 p) w,w⟫) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) {v : E} (hv : ⟪op (G.1 (N.c i x)) v,v⟫ = 0) (ξ : W) (w : E) :
    0 ≤ ⟪op (hess (inChart G i) x ξ ξ) v,v⟫+4*⟪op (fderiv ℝ (inChart G i) x ξ) v,w⟫+
      2*⟪op (G.1 (N.c i x)) w,w⟫ := by
  have T := twice_move (twice_line (smooth_at isOpen_ball (G.2.1 i) hx 2) ξ) v w
  have m := (T.localMin (Eventually.of_forall fun t => by
    simp only [zero_smul,add_zero]
    rw [hv]; exact hG _ _)).2
  simp only [zero_smul,add_zero] at m
  exact m

theorem touch_sum {G : N.sect P.twist} (hG : ∀ p w, 0 ≤ ⟪op (G.1 p) w,w⟫) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) {v : E} (hv : ⟪op (G.1 (N.c i x)) v,v⟫ = 0) {κ : Type} [Fintype κ]
    {ξ : κ → W} (hξ : Frame (N.a i x) ξ) (w : κ → E) :
    0 ≤ ⟪op ((N.Lap _ G).1 (N.c i x)) v,v⟫+
      N.κ i*∑ j, (4*⟪op (fderiv ℝ (inChart G i) x (ξ j)) v,w j⟫+
        2*⟪op (G.1 (N.c i x)) (w j),w j⟫) := by
  have l : (N.Lap _ G).1 (N.c i x) = N.κ i • ∑ k, hess (inChart G i) x (ξ k) (ξ k) := by
    rw [hξ.lapl]; exact lap_chart G.2 i hx
  rw [l,sum_form,← mul_add,← Finset.sum_add_distrib]
  refine mul_nonneg (N.pos i).le (Finset.sum_nonneg fun j _ => ?_)
  have := touch hG i hx hv (ξ j) (w j)
  linarith

theorem net_frame (i : N.ι) {x : W} (hx : x ∈ closedBall (0 : W) 3) :
    ∃ ξ : Fin (finrank ℝ W) → W, Frame (N.a i x) ξ :=
  exists_frame ((N.mild i).symm x hx) fun v => le_trans (by positivity) ((N.mild i).low x hx v)

namespace Force
variable {Q : N.Force P}

/-- The upper bound for the solutions. -/
theorem upper (Q : N.Force P) {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ C, 0 < C ∧
    ∀ t, 0 < t → t ≤ 1 → ∀ H, Q.Sol t H → ∀ p w,
      t*⟪op (H.1 p) w,w⟫ ≤ C*⟪op (M.1 p) w,w⟫ := by
  rcases degenerate E N with ⟨_,_⟩ | z
  swap
  · exact ⟨1,one_pos,fun t _ _ H _ p w => by rw [z p w]; simp⟩
  obtain ⟨C₁,C₁0,h₁⟩ := exists_le hM (N.Lap _ M)
  obtain ⟨C₂,C₂0,h₂⟩ := exists_le hM Q.B
  have pS : ∀ p, (sandS M Q.A).1 p ∈ Pos J := fun p v hv => by
    change 0 < ⟪op (sand (M.1 p) (Q.A.1 p)) v,v⟫
    rw [sand_form]
    refine Q.posA p _ fun e => ?_
    have := hM p v hv
    rw [e,inner_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨C₃,C₃0,h₃⟩ := exists_le pS M
  refine ⟨1+(C₁+C₂)*C₃,by positivity,fun t t0 t1 H h p w => ?_⟩
  obtain ⟨μ,i,x,hx,v,v0,ev,le⟩ := top hM H
  have hx4 : x ∈ ball (0 : W) 4 := closedBall_subset_ball (by norm_num) hx
  obtain ⟨ξ,hξ⟩ := net_frame (N := N) i (closedBall_subset_closedBall (by norm_num) hx)
  set m := ⟪op (M.1 (N.c i x)) v,v⟫ with hm
  have m0 : 0 < m := hM _ v v0
  have μ0 : 0 < μ := by
    have := h.pos (N.c i x) v v0
    rw [ev] at this
    exact pos_of_mul_pos_left this m0.le
  -- the difference is minimal at the point
  set G : N.sect P.twist := μ • M-H with hGd
  have Gf : ∀ p w, ⟪op (G.1 p) w,w⟫ = μ*⟪op (M.1 p) w,w⟫-⟪op (H.1 p) w,w⟫ := fun p w => by
    change ⟪μ • op (M.1 p) w-op (H.1 p) w,w⟫ = _
    rw [inner_sub_left,real_inner_smul_left]
  have hG : ∀ p w, 0 ≤ ⟪op (G.1 p) w,w⟫ := fun p w => by rw [Gf]; linarith [le p w]
  have Gv : ⟪op (G.1 (N.c i x)) v,v⟫ = 0 := by rw [Gf,ev,sub_self]
  have Hv : op (H.1 (N.c i x)) v = μ • op (M.1 (N.c i x)) v := by
    have : μ • op (M.1 (N.c i x)) v-op (H.1 (N.c i x)) v = 0 := null (hG _) Gv
    exact (sub_eq_zero.mp this).symm
  have T := touch_sum hG i hx4 Gv hξ (fun _ => 0)
  simp only [map_zero,inner_zero_right,mul_zero,add_zero,Finset.sum_const_zero] at T
  have LG : ⟪op ((N.Lap _ G).1 (N.c i x)) v,v⟫ = μ*⟪op ((N.Lap _ M).1 (N.c i x)) v,v⟫-
      ⟪op ((N.Lap _ H).1 (N.c i x)) v,v⟫ := by
    rw [hGd,map_sub,map_smul]
    change ⟪μ • op ((N.Lap _ M).1 (N.c i x)) v-op ((N.Lap _ H).1 (N.c i x)) v,v⟫ = _
    rw [inner_sub_left,real_inner_smul_left]
  have LH := value_form Q t h.pos i hx4 hξ v
  rw [← h.eq,Hv,map_smul,real_inner_smul_left,real_inner_smul_right] at LH
  have S0 : 0 ≤ N.κ i*∑ k, ⟪op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x (ξ k)) v),
      op (fderiv ℝ (inChart H i) x (ξ k)) v⟫ :=
    mul_nonneg (N.pos i).le (Finset.sum_nonneg fun k _ => Pos.nonneg (Pos.inv_mem (h.pos _)) _)
  have b₁ := h₁ (N.c i x) v
  have b₂ := h₂ (N.c i x) v
  have b₃ : m ≤ C₃*⟪op (Q.A.1 (N.c i x)) (op (M.1 (N.c i x)) v),op (M.1 (N.c i x)) v⟫ := by
    have := h₃ (N.c i x) v
    change _ ≤ C₃*⟪op (sand (M.1 (N.c i x)) (Q.A.1 (N.c i x))) v,v⟫ at this
    rwa [sand_form] at this
  set a := ⟪op (Q.A.1 (N.c i x)) (op (M.1 (N.c i x)) v),op (M.1 (N.c i x)) v⟫
  set b := ⟪op (Q.B.1 (N.c i x)) v,v⟫
  rw [LG,LH] at T
  have key : t*(μ*(μ*a)) ≤ C₁*μ*m+t*(C₂*m) := by
    have e₁ : μ*⟪op ((N.Lap _ M).1 (N.c i x)) v,v⟫ ≤ μ*(C₁*m) := mul_le_mul_of_nonneg_left b₁ μ0.le
    have e₂ : t*b ≤ t*(C₂*m) := mul_le_mul_of_nonneg_left b₂ t0.le
    linarith
  have ν : t*μ ≤ 1+(C₁+C₂)*C₃ := by
    set ν := t*μ with hν
    have ν0 : 0 < ν := mul_pos t0 μ0
    have k₂ : ν^2*m ≤ C₃*(C₁*ν+C₂)*m := by
      calc ν^2*m ≤ ν^2*(C₃*a) := mul_le_mul_of_nonneg_left b₃ (by positivity)
        _ = C₃*t*(t*(μ*(μ*a))) := by rw [hν]; ring
        _ ≤ C₃*t*(C₁*μ*m+t*(C₂*m)) := mul_le_mul_of_nonneg_left key (by positivity)
        _ = C₃*(C₁*ν+t^2*C₂)*m := by rw [hν]; ring
        _ ≤ C₃*(C₁*ν+1*C₂)*m := by
            have : t^2 ≤ 1 := pow_le_one₀ t0.le t1
            gcongr
        _ = _ := by ring
    have k₃ : ν^2 ≤ C₃*(C₁*ν+C₂) := le_of_mul_le_mul_right k₂ m0
    by_contra! g
    have g1 : 1 < ν := lt_of_le_of_lt (by nlinarith [mul_pos (add_pos C₁0 C₂0) C₃0]) g
    have : C₃*(C₁*ν+C₂) ≤ (C₁+C₂)*C₃*ν := by
      have : C₂*C₃*1 ≤ C₂*C₃*ν := mul_le_mul_of_nonneg_left g1.le (by positivity)
      linarith
    nlinarith
  calc t*⟪op (H.1 p) w,w⟫ ≤ t*(μ*⟪op (M.1 p) w,w⟫) := mul_le_mul_of_nonneg_left (le p w) t0.le
    _ = t*μ*⟪op (M.1 p) w,w⟫ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ν (Pos.nonneg (hM p) w)

/-- The lower bound for the solutions. -/
theorem lower (Q : N.Force P) {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) : ∃ C, 0 < C ∧
    ∀ t, 0 < t → t ≤ 1 → ∀ H, Q.Sol t H → ∀ p w,
      t*⟪op (M.1 p) w,w⟫ ≤ C*⟪op (H.1 p) w,w⟫ := by
  obtain ⟨C,C0,hC⟩ := Q.flip.upper (invS_pos hM)
  refine ⟨C,C0,fun t t0 t1 H h p w => ?_⟩
  have b : ∀ w, ⟪op (inv (H.1 p)) w,w⟫ ≤ C/t*⟪op (inv (M.1 p)) w,w⟫ := fun w => by
    have := hC t t0 t1 _ h.flip p w
    change t*⟪op (inv (H.1 p)) w,w⟫ ≤ C*⟪op (inv (M.1 p)) w,w⟫ at this
    rw [div_mul_eq_mul_div,le_div_iff₀ t0]; linarith
  have := Form.inv_le (Pos.inv_mem (h.pos p)) (Pos.inv_mem (hM p)) (div_pos C0 t0) b w
  rw [Pos.inv_inv (h.pos p),Pos.inv_inv (hM p),div_mul_eq_mul_div,le_div_iff₀ t0] at this
  linarith

/-- The terms of first order in the linearized equation have a sign. -/
theorem first_order {κ : Type} [Fintype κ] {h k g : Form J} {μ : ℝ} (hh : h ∈ Pos J)
    (Gf : ∀ w, ⟪op g w,w⟫ = μ*⟪op h w,w⟫-⟪op k w,w⟫) (g0 : ∀ w, 0 ≤ ⟪op g w,w⟫)
    {p q d α : κ → E} (hα : ∀ j, op h (α j) = p j) (hd : ∀ j, d j = μ • p j-q j) :
    μ*∑ j, ⟪op (inv h) (p j),p j⟫-∑ j, (2*⟪q j,α j⟫-⟪op k (α j),α j⟫)+
      ∑ j, (4*⟪d j,(-(1/2) : ℝ) • α j⟫+2*⟪op g ((-(1/2) : ℝ) • α j),(-(1/2) : ℝ) • α j⟫) ≤ 0 := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun j _ => ?_
  have n := g0 (α j)
  rw [form_smul,real_inner_smul_right,hd,inner_sub_left,real_inner_smul_left]
  rw [Gf] at n ⊢
  have e : ⟪op (inv h) (p j),p j⟫ = ⟪p j,α j⟫ := by rw [← hα j,Pos.left hh,real_inner_comm]
  rw [hα] at n ⊢
  rw [e]
  linarith

section Linear
variable {t : ℝ} {H : N.sect P.twist}

variable (Q) in
/-- The linearized operator minus a constant. -/
def shift (t : ℝ) (H : N.sect P.twist) (s : ℝ) : N.sect P.twist →ₗ[ℝ] N.sect P.twist :=
  N.Lap P.twist+(-Q.semi.lin t H+N.scal P.twist (-s))

theorem shift_apply (s : ℝ) (k : N.sect P.twist) :
    N.Lap P.twist k = Q.shift t H s k+Q.semi.lin t H k+s • k := by
  change _ = N.Lap _ k+(-(Q.semi.lin t H k)+(-s) • k)+Q.semi.lin t H k+s • k
  module

/-- The largest value of a solution of the linearized equation. -/
theorem Sol.linear_top (t0 : 0 < t) (h : Q.Sol t H) {s : ℝ} (s0 : 0 ≤ s) (k : N.sect P.twist) {μ : ℝ}
    (μ0 : 0 < μ) {i : N.ι} {x : W} (hx : x ∈ closedBall (0 : W) 1) {v : E}
    (ev : ⟪op (k.1 (N.c i x)) v,v⟫ = μ*⟪op (H.1 (N.c i x)) v,v⟫)
    (le : ∀ p w, ⟪op (k.1 p) w,w⟫ ≤ μ*⟪op (H.1 p) w,w⟫) :
    t*μ*⟪op (Q.B.1 (N.c i x)) v,v⟫ ≤ -⟪op ((Q.shift t H s k).1 (N.c i x)) v,v⟫ := by
  have hx4 : x ∈ ball (0 : W) 4 := closedBall_subset_ball (by norm_num) hx
  obtain ⟨ξ,hξ⟩ := net_frame (N := N) i (closedBall_subset_closedBall (by norm_num) hx)
  set f := Q.shift t H s k with hf
  set G : N.sect P.twist := μ • H-k with hGd
  have Gf : ∀ p w, ⟪op (G.1 p) w,w⟫ = μ*⟪op (H.1 p) w,w⟫-⟪op (k.1 p) w,w⟫ := fun p w => by
    change ⟪μ • op (H.1 p) w-op (k.1 p) w,w⟫ = _
    rw [inner_sub_left,real_inner_smul_left]
  have hG : ∀ p w, 0 ≤ ⟪op (G.1 p) w,w⟫ := fun p w => by rw [Gf]; linarith [le p w]
  have Gv : ⟪op (G.1 (N.c i x)) v,v⟫ = 0 := by rw [Gf,ev,sub_self]
  have kv : op (k.1 (N.c i x)) v = μ • op (H.1 (N.c i x)) v := by
    have : μ • op (H.1 (N.c i x)) v-op (k.1 (N.c i x)) v = 0 := null (hG _) Gv
    exact (sub_eq_zero.mp this).symm
  have ph : H.1 (N.c i x) ∈ Pos J := h.pos _
  let α : Fin (finrank ℝ W) → E :=
    fun j => op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x (ξ j)) v)
  have hα : ∀ j, op (H.1 (N.c i x)) (α j) = op (fderiv ℝ (inChart H i) x (ξ j)) v :=
    fun j => Pos.right ph _
  have dG : ∀ j, op (fderiv ℝ (inChart G i) x (ξ j)) v =
      μ • op (fderiv ℝ (inChart H i) x (ξ j)) v-op (fderiv ℝ (inChart k i) x (ξ j)) v := fun j => by
    have j₁ : N.jet G.1 i x = μ • N.jet H.1 i x-N.jet k.1 i x := by
      rw [hGd,jet_sub _ _ i hx4,jet_smul _ _ i hx4]
    exact congrArg (fun z : Form J × (W →L[ℝ] Form J) => op (z.2 (ξ j)) v) j₁
  have LG : ⟪op ((N.Lap _ G).1 (N.c i x)) v,v⟫ = μ*⟪op ((N.Lap _ H).1 (N.c i x)) v,v⟫-
      ⟪op ((N.Lap _ k).1 (N.c i x)) v,v⟫ := by
    rw [hGd,map_sub,map_smul]
    change ⟪μ • op ((N.Lap _ H).1 (N.c i x)) v-op ((N.Lap _ k).1 (N.c i x)) v,v⟫ = _
    rw [inner_sub_left,real_inner_smul_left]
  have LH := value_form Q t h.pos i hx4 hξ v
  rw [← h.eq] at LH
  have Lk : ⟪op ((N.Lap _ k).1 (N.c i x)) v,v⟫ = ⟪op (f.1 (N.c i x)) v,v⟫+
      ⟪op ((Q.semi.lin t H k).1 (N.c i x)) v,v⟫+s*⟪op (k.1 (N.c i x)) v,v⟫ := by
    rw [shift_apply (Q := Q) (t := t) (H := H) s k,← hf]
    change ⟪op (f.1 (N.c i x)) v+op ((Q.semi.lin t H k).1 (N.c i x)) v+
      s • op (k.1 (N.c i x)) v,v⟫ = _
    rw [inner_add_left,inner_add_left,real_inner_smul_left]
  have LL := lin_form Q t h.pos k i hx4 hξ v hα
  rw [kv,real_inner_smul_right] at LL
  rw [ev] at Lk
  have T := touch_sum hG i hx4 Gv hξ (fun j => (-(1/2) : ℝ) • α j)
  have S := mul_nonpos_of_nonneg_of_nonpos (N.pos i).le
    (first_order ph (Gf (N.c i x)) (hG (N.c i x)) hα dG)
  have p₁ : 0 ≤ t*μ*⟪op (Q.A.1 (N.c i x)) (op (H.1 (N.c i x)) v),op (H.1 (N.c i x)) v⟫ :=
    mul_nonneg (mul_nonneg t0.le μ0.le) (Pos.nonneg (Q.posA _) _)
  have p₂ : 0 ≤ s*(μ*⟪op (H.1 (N.c i x)) v,v⟫) :=
    mul_nonneg s0 (mul_nonneg μ0.le (Pos.nonneg ph v))
  rw [LG,LH,Lk,LL] at T
  linarith

/-- The bound for the linearized equation. -/
theorem Sol.linear_bound (t0 : 0 < t) (h : Q.Sol t H) : ∃ c, ∀ s : ℝ, 0 ≤ s → ∀ k,
    N.nm P.twist 0 k ≤ c*N.nm P.twist 0 (Q.shift t H s k) := by
  rcases degenerate E N with ⟨_,_⟩ | z
  swap
  · refine ⟨0,fun s _ k => ?_⟩
    have : k = 0 := Subtype.ext (funext fun p => op_injective (ContinuousLinearMap.ext fun w => by
      rw [z p w,map_zero,map_zero]))
    rw [this,map_zero,zero_mul]
  obtain ⟨C₁,C₁0,h₁⟩ := exists_low h.pos
  obtain ⟨C₂,C₂0,h₂⟩ := exists_le Q.posB H
  set C₃ := N.nm P.twist 0 H
  have C₃0 : 0 ≤ C₃ := apply_nonneg _ _
  have main : ∀ s : ℝ, 0 ≤ s → ∀ k : N.sect P.twist, ∀ p w, ⟪op (k.1 p) w,w⟫ ≤
      C₁*C₂/t*N.nm P.twist 0 (Q.shift t H s k)*⟪op (H.1 p) w,w⟫ := by
    intro s s0 k p w
    set f := Q.shift t H s k
    set F := N.nm P.twist 0 f
    have F0 : 0 ≤ F := apply_nonneg _ _
    obtain ⟨μ,i,x,hx,v,v0,ev,le⟩ := top h.pos k
    refine (le p w).trans (mul_le_mul_of_nonneg_right ?_ (Pos.nonneg (h.pos p) w))
    rcases le_or_gt μ 0 with μ0 | μ0
    · exact μ0.trans (by positivity)
    have hx2 : x ∈ closedBall (0 : W) 2 := closedBall_subset_closedBall (by norm_num) hx
    have fin := h.linear_top t0 s0 k μ0 hx ev le
    have fb : -⟪op (f.1 (N.c i x)) v,v⟫ ≤ F*(C₁*(C₂*⟪op (Q.B.1 (N.c i x)) v,v⟫)) := by
      have b₁ := (abs_le.mp (form_le (f.1 (N.c i x)) v)).1
      have b₂ : ‖f.1 (N.c i x)‖ ≤ F := (nm_spec f 0 i).point hx2
      have b₃ := h₁ i x hx2 v
      have b₄ := h₂ (N.c i x) v
      calc _ ≤ ‖f.1 (N.c i x)‖*‖v‖^2 := by linarith
        _ ≤ F*(C₁*⟪op (H.1 (N.c i x)) v,v⟫) := mul_le_mul b₂ b₃ (by positivity) F0
        _ ≤ _ := by gcongr
    have b0 : 0 < ⟪op (Q.B.1 (N.c i x)) v,v⟫ := Q.posB _ v v0
    have : t*μ ≤ F*(C₁*C₂) := by
      refine le_of_mul_le_mul_right ?_ b0
      linarith
    calc μ = t*μ/t := by field_simp
      _ ≤ F*(C₁*C₂)/t := div_le_div_of_nonneg_right this t0.le
      _ = _ := by ring
  refine ⟨C₁*C₂/t*C₃,fun s s0 k => ?_⟩
  have b₂' := main s s0 (-k)
  have b₁' := main s s0 k
  rw [map_neg,map_neg_eq_map] at b₂'
  set F := N.nm P.twist 0 (Q.shift t H s k)
  have F0 : 0 ≤ F := apply_nonneg _ _
  refine nm_le (by positivity) fun i => below_zero.mpr fun x hx => ?_
  refine norm_le (by positivity) fun w => ?_
  have up : ⟪op (H.1 (N.c i x)) w,w⟫ ≤ C₃*‖w‖^2 := by
    refine (le_abs_self _).trans ((form_le _ w).trans ?_)
    have : ‖H.1 (N.c i x)‖ ≤ C₃ := (nm_spec H 0 i).point hx
    gcongr
  have b₁ := b₁' (N.c i x) w
  have b₂ := b₂' (N.c i x) w
  change ⟪-op (k.1 (N.c i x)) w,w⟫ ≤ _ at b₂
  rw [inner_neg_left] at b₂
  have b₃ : C₁*C₂/t*F*⟪op (H.1 (N.c i x)) w,w⟫ ≤ C₁*C₂/t*C₃*F*‖w‖^2 := by
    calc _ ≤ C₁*C₂/t*F*(C₃*‖w‖^2) := by gcongr
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Linear
end Force

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
