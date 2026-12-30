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

public import LeanK6.Rigidity.HarmonicForms.Linear
public import LeanK6.Rigidity.HarmonicForms.Partition
public import LeanK6.Rigidity.HarmonicForms.Local

@[expose] public section

set_option autoImplicit false

/-! §4.1. The operator minus a large constant is surjective on the smooth
equivariant functions: the local solutions are cut off, averaged and
added, and the error is removed by successive approximation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

variable (N) in
/-- The scalar equations in the charts can be solved. -/
def Solver : Prop := ∀ i, ∃ (A : W → W →L[ℝ] W) (Λ : ℝ), Ample A Λ ∧
  (∀ x ∈ ball (0 : W) (7/2), A x = N.a i x) ∧ Solvable A

theorem half_sub : ball (0 : W) (7/2) ⊆ ball 0 4 := ball_subset_ball (by norm_num)
theorem three_sub : closedBall (0 : W) 3 ⊆ ball 0 (7/2) := closedBall_subset_ball (by norm_num)

/-- Multiplication of vectors by scalars. -/
abbrev sm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.lsmul ℝ ℝ

/-- The commutator of the operator with the cutoff function. -/
def defect (i : N.ι) (w : W → V) (x : W) : V :=
  N.κ i • ((2 : ℝ) • cross (sm V) (N.a i) (bump₂ W) w x + lapl (N.a i) (bump₂ W) x • w x)

theorem defect_eq {i : N.ι} {A : W → W →L[ℝ] W} {Λ : ℝ} (am : Ample A Λ)
    (hA : ∀ x ∈ ball (0 : W) (7/2), A x = N.a i x) {t C₀ : ℝ} {h w : W → V}
    (h2 : ∀ x, x ∉ closedBall (0 : W) 2 → h x = 0) (s : Sol A (N.κ i) t C₀ h w)
    {x : W} (hx : x ∈ ball (0 : W) (7/2)) :
    N.κ i • lapl (N.a i) (fun x => bump₂ W x • w x) x - t • (bump₂ W x • w x) + h x =
      defect i w x := by
  have ax := hA x hx
  have p := lapl_bilin (sm V) (a := N.a i) (x := x) (fun v w => by
      rw [← ax]; exact am.mild.symm x (mem_univ x) v w) (fun v => by
      rw [← ax]
      exact le_trans (by positivity) (am.mild.low x (mem_univ x) v))
    (u := bump₂ W) (v := w) ((bump₂ W).contDiff.contDiffAt)
    (s.smooth.contDiffAt.of_le (by norm_num))
  have e : lapl (N.a i) w x = lapl A w x := by rw [lapl,lapl,ax]
  have θh : bump₂ W x • h x = h x := by
    by_cases hx2 : x ∈ closedBall (0 : W) 2
    · rw [(bump₂ W).one_of_mem_closedBall hx2,one_smul]
    · rw [h2 x hx2,smul_zero]
  have q : N.κ i • (bump₂ W x • lapl (N.a i) w x) = t • (bump₂ W x • w x) - h x := by
    rw [smul_comm,e,show N.κ i • lapl A w x = t • w x-h x by rw [← s.eq x,sub_sub_cancel],
      smul_sub,θh,smul_comm]
  change N.κ i • lapl (N.a i) (fun x => sm V (bump₂ W x) (w x)) x-t • (bump₂ W x • w x)+h x = _
  rw [p,smul_add,defect]
  change N.κ i • (lapl (N.a i) (bump₂ W) x • w x+(2 : ℝ) • cross (sm V) (N.a i) (bump₂ W) w x)+
    N.κ i • (bump₂ W x • lapl (N.a i) w x)-t • (bump₂ W x • w x)+h x = _
  rw [q,add_comm (lapl (N.a i) (bump₂ W) x • w x)]
  abel

theorem defect_bound (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (i : N.ι) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ w : W → V, ContDiff ℝ ∞ w → ∀ S, 0 ≤ S → Below (k+1) univ w S →
      Below k (closedBall 0 3) (defect i w) (K*S) := by
  have ha := (N.smooth i).mono (half_sub (W := W))
  have hθ : ContDiffOn ℝ ∞ (bump₂ W) (ball 0 (7/2)) := (bump₂ W).contDiff.contDiffOn
  obtain ⟨Ma,Ma1,hMa⟩ := exists_below (isCompact_closedBall (0 : W) 3) isOpen_ball three_sub ha k
  obtain ⟨M₁,M₁1,hM₁⟩ := exists_below (isCompact_closedBall (0 : W) 3) isOpen_ball three_sub
    (smooth_fderiv isOpen_ball hθ) k
  obtain ⟨M₂,M₂1,hM₂⟩ := exists_below (isCompact_closedBall (0 : W) 3) isOpen_ball three_sub
    (smooth_lapl isOpen_ball ha hθ) k
  have a0 := zero_le_one.trans Ma1
  have b0 := zero_le_one.trans M₁1
  have c0 := zero_le_one.trans M₂1
  have κ0 := (N.pos i).le
  refine ⟨N.κ i*(2*(finrank ℝ W*(‖sm V‖*2^k*(2^k*M₁*Ma)))+‖sm V‖*2^k*M₂),by positivity,
    fun w hw S S0 hS => ?_⟩
  have hw' : ContDiffOn ℝ ∞ w (ball 0 (7/2)) := hw.contDiffOn
  have w₁ : Below k (closedBall 0 3) w S := hS.mono (Nat.le_succ k) (subset_univ _) le_rfl
  have w₂ : Below k (closedBall 0 3) (fderiv ℝ w) S :=
    (below_succ.mp hS).2.mono le_rfl (subset_univ _) le_rfl
  have s₁ := below_cross isOpen_ball three_sub (sm V) ha hθ hw' hMa hM₁ w₂
  have s₂ := Below.bilin isOpen_ball three_sub (sm V) (smooth_lapl isOpen_ball ha hθ) hw' hM₂ w₁
  have c₁ := smooth_cross isOpen_ball (sm V) ha hθ hw'
  have c₂ : ContDiffOn ℝ ∞ (fun x => sm V (lapl (N.a i) (bump₂ W) x) (w x)) (ball 0 (7/2)) :=
    (smooth_lapl isOpen_ball ha hθ).smul hw'
  have s₃ := ((s₁.smul isOpen_ball three_sub 2 c₁).add isOpen_ball three_sub
    (c₁.const_smul 2) c₂ s₂).smul isOpen_ball three_sub (N.κ i) ((c₁.const_smul 2).add c₂)
  refine Below.mono s₃ le_rfl subset_rfl (le_of_eq ?_)
  rw [abs_of_nonneg κ0,abs_two]; ring

theorem bump_smul {w : W → V} (hw : ContDiff ℝ ∞ w) : Bump (fun x => bump₂ W x • w x) :=
  ⟨(bump₂ W).contDiff.smul hw,fun x hx => by beta_reduce; rw [bump₂_off hx,zero_smul]⟩

theorem Bump.add {h h' : W → V} (hh : Bump h) (hh' : Bump h') : Bump (fun x => h x+h' x) :=
  ⟨hh.1.add hh'.1,fun x hx => by beta_reduce; rw [hh.2 x hx,hh'.2 x hx,add_zero]⟩

theorem Bump.smul (r : ℝ) {h : W → V} (hh : Bump h) : Bump (fun x => r • h x) :=
  ⟨hh.1.const_smul r,fun x hx => by beta_reduce; rw [hh.2 x hx,smul_zero]⟩

theorem ext_add (i : N.ι) (h h' : W → V) (p : X) :
    N.ext i (fun x => h x+h' x) p = N.ext i h p+N.ext i h' p := by
  by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = p
  · obtain ⟨x,hx,rfl⟩ := ex
    rw [ext_at i _ hx,ext_at i _ hx,ext_at i _ hx,Rotations.total_add]
  · push Not at ex
    rw [ext_none i _ ex,ext_none i _ ex,ext_none i _ ex,add_zero]

theorem ext_smul (i : N.ι) (r : ℝ) (h : W → V) (p : X) :
    N.ext i (fun x => r • h x) p = r • N.ext i h p := by
  by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = p
  · obtain ⟨x,hx,rfl⟩ := ex
    rw [ext_at i _ hx,ext_at i _ hx,Rotations.total_smul]
  · push Not at ex
    rw [ext_none i _ ex,ext_none i _ ex,smul_zero]

theorem av_add (i : N.ι) (h h' : W → V) (p : X) :
    N.av ρ i (fun x => h x+h' x) p = N.av ρ i h p+N.av ρ i h' p := by
  rw [av,av,av,← finsum_add_distrib (av_support i h p) (av_support i h' p)]
  exact finsum_congr fun g => by rw [ext_add,map_add]

theorem av_smul (i : N.ι) (r : ℝ) (h : W → V) (p : X) :
    N.av ρ i (fun x => r • h x) p = r • N.av ρ i h p := by
  have m : r • N.av ρ i h p = ∑ᶠ g : Γ, r • ρ g (N.ext i h (g⁻¹ • p)) := by
    have q := ((r • LinearMap.id : V →ₗ[ℝ] V).toAddMonoidHom).map_finsum
      (av_support (ρ := ρ) i h p)
    exact q
  rw [m,av]
  exact finsum_congr fun g => by rw [ext_smul,map_smul]

/-- The average as an equivariant function. -/
def avS (ρ : Γ →* (V →L[ℝ] V)) (i : N.ι) (h : W → V) (hh : Bump h) : N.sect ρ :=
  ⟨N.av ρ i h,av_mem hh⟩

/-- The error of the approximate solution. -/
def errS (i : N.ι) (t : ℝ) (h w : W → V) (x : W) : V :=
  N.κ i • lapl (N.a i) (fun x => bump₂ W x • w x) x + ((-t) • (bump₂ W x • w x) + h x)

theorem err_bump (i : N.ι) (t : ℝ) {h w : W → V} (hh : Bump h) (hw : ContDiff ℝ ∞ w) :
    Bump (errS i t h w) :=
  (bump_lapl (bump_smul hw)).add (((bump_smul hw).smul (-t)).add hh)

/-- The equation satisfied by the approximate solution. -/
theorem approx_eq (t : ℝ) (f : N.sect ρ) (w : N.ι → W → V) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    f-(N.Lap ρ+N.scal ρ (-t)) (-∑ i, avS ρ i _ (bump_smul (hw i))) =
      ∑ i, avS ρ i (errS i t (N.part i f.1) (w i)) (err_bump i t (part_bump i f.2) (hw i)) := by
  have F : f = ∑ i, avS ρ i (N.part i f.1) (part_bump i f.2) := by
    refine Subtype.ext (funext fun p => ?_)
    rw [Submodule.coe_sum,Finset.sum_apply]
    exact (sum_part f.2 p).symm
  have L : ∀ i, (N.Lap ρ+N.scal ρ (-t)) (avS ρ i _ (bump_smul (hw i))) =
      avS ρ i (errS i t (N.part i f.1) (w i)) (err_bump i t (part_bump i f.2) (hw i)) -
        avS ρ i (N.part i f.1) (part_bump i f.2) := by
    intro i
    refine Subtype.ext (funext fun p => ?_)
    change N.lap (N.av ρ i _) p+(-t) • N.av ρ i _ p =
      N.av ρ i (errS i t (N.part i f.1) (w i)) p-N.av ρ i (N.part i f.1) p
    rw [lap_av (bump_smul (hw i))]
    have e₁ : N.av ρ i (errS i t (N.part i f.1) (w i)) p = _ := av_add i _ _ p
    rw [e₁,av_add i (fun x => (-t) • (bump₂ W x • w i x)),av_smul i (-t)]
    abel
  rw [map_neg,map_sum,sub_neg_eq_add]
  simp_rw [L]
  rw [Finset.sum_sub_distrib,← F]
  abel

theorem err_nm (ρ : Γ →* (V →L[ℝ] V)) (i : N.ι) (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ {A : W → W →L[ℝ] W}
    {Λ : ℝ}, Ample A Λ → (∀ x ∈ ball (0 : W) (7/2), A x = N.a i x) → ∀ {t C₀ : ℝ} (f : N.sect ρ)
    {w : W → V} (s : Sol A (N.κ i) t C₀ (N.part i f.1) w), ∀ S, 0 ≤ S → Below (k+1) univ w S →
      N.nm ρ k (avS ρ i (errS i t (N.part i f.1) w)
        (err_bump i t (part_bump i f.2) s.smooth)) ≤ K*S := by
  obtain ⟨Q,Q0,hQ⟩ := av_bound (N := N) ρ i k
  obtain ⟨K,K0,hK⟩ := defect_bound (N := N) V i k
  refine ⟨Q*K,by positivity,fun {A Λ} am hA {t C₀} f {w} s S S0 hS => ?_⟩
  rw [mul_assoc]
  refine hQ _ (err_bump i t (part_bump i f.2) s.smooth) _ (by positivity) ?_
  refine (hK w s.smooth S S0 hS).congr isOpen_ball three_sub fun x hx => ?_
  rw [← defect_eq am hA (fun x hx => part_off i f.1 hx) s hx,errS,neg_smul,sub_eq_add_neg,add_assoc]

theorem cut_nm (ρ : Γ →* (V →L[ℝ] V)) (i : N.ι) (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (w : W → V)
    (hw : ContDiff ℝ ∞ w), ∀ S, 0 ≤ S → Below k univ w S →
      N.nm ρ k (avS ρ i _ (bump_smul hw)) ≤ K*S := by
  obtain ⟨Q,Q0,hQ⟩ := av_bound (N := N) ρ i k
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : W) 3) isOpen_ball three_sub
    ((bump₂ W).contDiff.contDiffOn) k
  have M0 := zero_le_one.trans M1
  refine ⟨Q*(‖sm V‖*2^k*M),by positivity,fun w hw S S0 hS => ?_⟩
  rw [mul_assoc]
  refine hQ _ (bump_smul hw) _ (by positivity) ?_
  exact Below.bilin isOpen_ball three_sub (sm V) (bump₂ W).contDiff.contDiffOn hw.contDiffOn hM
    (hS.mono le_rfl (subset_univ _) le_rfl)

theorem part_support (i : N.ι) (f : N.sect ρ) : HasCompactSupport (N.part i f.1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : W) 2) fun _ hx => part_off i f.1 hx

/-- The operator minus a large constant is surjective. -/
theorem surj_large [FiniteDimensional ℝ V] (S : N.Solver) (ρ : Γ →* (V →L[ℝ] V)) :
    ∃ l, 0 < l ∧ ∀ t, l ≤ t → Function.Surjective (N.Lap ρ+N.scal ρ (-t)) := by
  choose A Λ am hA sv using S
  choose C₀ C₀0 solve using fun i => solve_vec (V := V) (sv i)
  choose C₁ l₁ C₁0 l₁1 first using fun i => sol_first (V := V) (am i) (N.pos i) (C₀0 i)
  choose P P0 hP using fun i k => part_bound (N := N) ρ i k
  choose E E0 hE using fun i k => err_nm (N := N) ρ i k
  choose U U0 hU using fun i k => cut_nm (N := N) ρ i k
  set G := ∑ i, E i 0*(C₁ i*P i 0) with hG
  have G0 : 0 ≤ G := Finset.sum_nonneg fun i _ =>
    mul_nonneg (E0 i 0) (mul_nonneg (C₁0 i) (P0 i 0))
  have L0 : 0 ≤ ∑ i, l₁ i := Finset.sum_nonneg fun i _ => zero_le_one.trans (l₁1 i)
  refine ⟨∑ i, l₁ i+(2*G+1)^2,by positivity,fun t ht => ?_⟩
  have t₁ : ∀ i, l₁ i ≤ t := fun i => by
    have := Finset.single_le_sum (fun i _ => zero_le_one.trans (l₁1 i)) (Finset.mem_univ i)
    have h₂ : 0 ≤ (2*G+1)^2 := by positivity
    linarith
  have t₂ : (2*G+1)^2 ≤ t := by linarith
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) t₂
  have q : 2*G+1 ≤ √t := Real.le_sqrt_of_sq_le t₂
  have q0 : 0 < √t := lt_of_lt_of_le (by positivity) q
  choose D D0 hD using fun i k => sol_all (V := V) (am i) (N.pos i) t0 (C₀0 i) k
  set Z := fun k => ∑ i, E i (k+1)*P i (k+1) with hZ
  have Z0 : ∀ k, 0 ≤ Z k := fun k => Finset.sum_nonneg fun i _ => mul_nonneg (E0 _ _) (P0 _ _)
  choose T T0 hT using fun i k => sol_top (V := V) (am i) (N.pos i) t0 (C₀0 i) k
    (ε := 1/(4*(Z k+1))) (by have := Z0 k; positivity)
  obtain ⟨B,-,hB⟩ := low_bound (N := N) (ρ := ρ) (low_scalar (-t))
  refine surj_of_approx _ hB (C := fun k => ∑ i, E i (k+1)*(T i k*P i k))
    (D := fun k => ∑ i, U i k*(D i k*P i k)) fun f => ?_
  choose w sol using fun i => solve i (N.κ i) (N.pos i) t t0 (N.part i f.1) (part_smooth i f.2)
    (part_support i f)
  have F0 : ∀ k, 0 ≤ N.nm ρ k f := fun k => apply_nonneg _ _
  refine ⟨-∑ i, avS ρ i _ (bump_smul (sol i).smooth),?_,fun k => ?_,fun k => ?_⟩
  · rw [approx_eq t f w fun i => (sol i).smooth]
    refine (Finset.le_sum_of_subadditive (N.nm ρ 0) (map_zero _).le (map_add_le_add _) _ _).trans ?_
    have each : ∀ i, N.nm ρ 0 (avS ρ i (errS i t (N.part i f.1) (w i))
        (err_bump i t (part_bump i f.2) (sol i).smooth)) ≤
          E i 0*(C₁ i*P i 0)*(N.nm ρ 0 f/√t) := fun i => by
      have b := first i t (t₁ i) _ _ (sol i) (P i 0*N.nm ρ 0 f)
        (mul_nonneg (P0 i 0) (F0 0)) fun x => (hP i 0 f).point (mem_univ x)
      refine (hE i 0 (am i) (hA i) f (sol i) _ (by
        have := C₁0 i; have := P0 i 0; have := F0 0; positivity) b).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [← Finset.sum_mul]
    change G*(N.nm ρ 0 f/√t) ≤ _
    calc G*(N.nm ρ 0 f/√t) = G/√t*N.nm ρ 0 f := by ring
      _ ≤ 1/2*N.nm ρ 0 f := by
          refine mul_le_mul_of_nonneg_right ?_ (F0 0)
          rw [div_le_iff₀ q0]; linarith
  · rw [approx_eq t f w fun i => (sol i).smooth]
    refine (Finset.le_sum_of_subadditive (N.nm ρ (k+1)) (map_zero _).le (map_add_le_add _) _ _).trans ?_
    have z := Z0 k
    have each : ∀ i, N.nm ρ (k+1) (avS ρ i (errS i t (N.part i f.1) (w i))
        (err_bump i t (part_bump i f.2) (sol i).smooth)) ≤
          E i (k+1)*P i (k+1)*(1/(4*(Z k+1))*N.nm ρ (k+1) f)+
            E i (k+1)*(T i k*P i k)*N.nm ρ k f := fun i => by
      have b := hT i k _ _ (part_smooth i f.2) (sol i) _ _ (hP i (k+1) f) (hP i k f)
      have e₁ := P0 i (k+1); have e₂ := P0 i k; have e₃ := F0 k; have e₄ := F0 (k+1)
      have e₅ := T0 i k
      refine (hE i (k+1) (am i) (hA i) f (sol i) _ (by positivity) b).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
    refine add_le_add ?_ le_rfl
    change Z k*(1/(4*(Z k+1))*N.nm ρ (k+1) f) ≤ _
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (F0 (k+1))
    rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith
  · rw [map_neg_eq_map]
    refine (Finset.le_sum_of_subadditive (N.nm ρ k) (map_zero _).le (map_add_le_add _) _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have b := (hD i k _ _ (part_smooth i f.2) (sol i) _ (hP i k f)).mono (Nat.le_succ k)
      subset_rfl le_rfl
    have e₁ := P0 i k; have e₂ := D0 i k; have e₃ := F0 k
    refine (hU i k (w i) (sol i).smooth _ (by positivity) b).trans (le_of_eq ?_)
    ring

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net
end
