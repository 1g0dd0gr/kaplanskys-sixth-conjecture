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

@[expose] public section

set_option autoImplicit false

/-! §4.1. Equations whose leading term is the invariant second order
operator and whose other terms are a smooth function of the solution and
its first derivatives: bounds of all orders, limits of solutions, and the
solution for nearby parameters. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped ContDiff

section Compose
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The product rule with only linear growth in the derivatives of top order,
with some constant. -/
theorem exists_tame {V₁ V₂ V₃ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    (T : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (n : ℕ) : ∃ C, 0 ≤ C ∧ (∀ v w, ‖T v w‖ ≤ C*‖v‖*‖w‖) ∧
      ∀ {U B : Set W} {f : W → V₁} {g : W → V₂} {M M' m m' : ℝ}, IsOpen U → B ⊆ U →
        ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U → Below (n+1) B f M → Below (n+1) B g M' →
          Below n B f m → Below n B g m' →
            Below (n+1) B (fun x => T (f x) (g x)) (C*(m*m'+M*m'+m*M')) := by
  have T0 : 0 ≤ ‖T‖ := T.opNorm_nonneg
  have P1 : (1 : ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  refine ⟨‖T‖*2^(n+1),by positivity,fun v w => ?_,?_⟩
  · refine (T.le_opNorm₂ v w).trans ?_
    calc ‖T‖*‖v‖*‖w‖ = ‖T‖*1*‖v‖*‖w‖ := by ring
      _ ≤ _ := by gcongr
  · intro U B f g M M' m m' oU hU hf hg h h' l l' j hj x hx
    have M0 := h.nonneg hx
    have M0' := h'.nonneg hx
    have m0 := l.nonneg hx
    have m0' := l'.nonneg hx
    refine (Below.tame oU hU T hf hg h h' l l' j hj x hx).trans ?_
    have h₁ : M*m'+m*M' ≤ 2^(n+1)*(M*m'+m*M') := le_mul_of_one_le_left (by positivity) P1
    calc ‖T‖*(2^(n+1)*m*m'+M*m'+m*M') ≤ ‖T‖*(2^(n+1)*(m*m'+M*m'+m*M')) :=
          mul_le_mul_of_nonneg_left (by linarith) T0
      _ = _ := by ring

/-- A smooth function of a function, with linear growth in the derivatives of
top order. -/
theorem comp_tame (Z V : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) {M D : ℝ} (M0 : 0 ≤ M) (D1 : 1 ≤ D) : ∃ C, 0 ≤ C ∧
      ∀ {U B : Set W} {U' A : Set Z} {f : Z → V} {φ : W → Z} {R : ℝ}, IsOpen U → B ⊆ U →
        IsOpen U' → ContDiffOn ℝ ∞ f U' → ContDiffOn ℝ ∞ φ U → MapsTo φ U U' → MapsTo φ B A →
          Below (n+1) A f M → Below n B φ D → Below (n+1) B φ R →
            Below (n+1) B (fun x => f (φ x)) (C*(1+R)) := by
  have D0 : 0 ≤ D := zero_le_one.trans D1
  let T := ContinuousLinearMap.compL ℝ W Z V
  obtain ⟨K,K0,hK⟩ : ∃ K, 0 ≤ K ∧ ((∀ v w, ‖T v w‖ ≤ K*‖v‖*‖w‖) ∧
      ∀ m, n = m+1 → ∀ {U B : Set W} {f : W → Z →L[ℝ] V} {g : W → W →L[ℝ] Z} {M M' m₁ m' : ℝ},
        IsOpen U → B ⊆ U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U → Below n B f M →
          Below n B g M' → Below m B f m₁ → Below m B g m' →
            Below n B (fun x => T (f x) (g x)) (K*(m₁*m'+M*m'+m₁*M'))) := by
    cases n with
    | zero =>
      obtain ⟨K,K0,h,-⟩ := exists_tame (W := W) T 0
      exact ⟨K,K0,h,fun m hm => absurd hm (Nat.succ_ne_zero m).symm⟩
    | succ n =>
      obtain ⟨K,K0,h,h'⟩ := exists_tame (W := W) T n
      refine ⟨K,K0,h,fun m hm => ?_⟩
      obtain rfl := Nat.succ_injective hm
      exact h'
  obtain ⟨hK,hK'⟩ := hK
  set M₁ := n.factorial*M*D^n with hM₁
  have M₁0 : 0 ≤ M₁ := by positivity
  refine ⟨M+K*(3*M₁*D),by positivity,?_⟩
  intro U B U' A f φ R oU hU oU' hf hφ maps mem hA hD hR
  rw [below_succ]
  have key : ∀ x ∈ B, 0 ≤ R := fun x hx => hR.nonneg hx
  refine ⟨fun x hx => ?_,?_⟩
  · have R0 := key x hx
    refine (hA.point (mem hx)).trans ?_
    calc M = M*1 := (mul_one M).symm
      _ ≤ (M+K*(3*M₁*D))*(1+R) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · linarith
  have e : EqOn (fderiv ℝ fun x => f (φ x)) (fun x => T (fderiv ℝ f (φ x)) (fderiv ℝ φ x)) U := by
    intro x hx
    exact fderiv_comp x ((hf.contDiffAt (oU'.mem_nhds (maps hx))).differentiableAt (by simp))
      ((hφ.contDiffAt (oU.mem_nhds hx)).differentiableAt (by simp))
  refine Below.congr ?_ oU hU e
  have sf : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f (φ x)) U :=
    (hf.fderiv_of_isOpen oU' (by norm_num)).comp hφ maps
  have sφ : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen oU (by norm_num)
  have dA := (below_succ.mp hA).2
  have dR := (below_succ.mp hR).2
  have b₁ : Below n B (fun x => fderiv ℝ f (φ x)) M₁ :=
    Below.comp oU hU oU' (hf.fderiv_of_isOpen oU' (by norm_num)) hφ maps mem dA D1 hD
  have fin : ∀ x ∈ B, K*(3*M₁*D)*(1+R) ≤ (M+K*(3*M₁*D))*(1+R) := fun x hx => by
    have R0 := key x hx
    gcongr
    exact le_add_of_nonneg_left M0
  rcases Nat.eq_zero_or_pos n with n0 | pn
  · intro j hj x hx
    have R0 := key x hx
    refine le_trans ?_ (fin x hx)
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    calc ‖T (fderiv ℝ f (φ x)) (fderiv ℝ φ x)‖ ≤ K*‖fderiv ℝ f (φ x)‖*‖fderiv ℝ φ x‖ := hK _ _
      _ ≤ K*M₁*R := by
          have h₁ := b₁.point hx
          have h₂ := dR.point hx
          gcongr
      _ ≤ K*(3*M₁*D)*(1+R) := by
          have h₁ : M₁ ≤ 3*M₁*D := by nlinarith
          calc K*M₁*R ≤ K*M₁*(1+R) := by gcongr; linarith
            _ ≤ _ := by gcongr
  · obtain ⟨m,hm⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hD' : Below (m+1) B φ D := by rw [← hm]; exact hD
    have t := hK' m hm oU hU sf sφ b₁ dR (b₁.mono (by omega) subset_rfl le_rfl)
      (below_succ.mp hD').2
    intro j hj x hx
    have R0 := key x hx
    refine (t j hj x hx).trans (le_trans ?_ (fin x hx))
    calc K*(M₁*D+M₁*D+M₁*R) ≤ K*(3*M₁*D*(1+R)) := by
          have h₁ : M₁*R ≤ M₁*D*R := by
            refine mul_le_mul_of_nonneg_right ?_ R0
            exact le_mul_of_one_le_right M₁0 D1
          have h₂ : 0 ≤ M₁*D*R := by positivity
          have h₃ : 0 ≤ M₁*D := by positivity
          refine mul_le_mul_of_nonneg_left ?_ K0
          linarith
      _ = _ := by ring

/-- A function with its point and its derivative. -/
theorem below_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U B : Set W} (oU : IsOpen U)
    (hU : B ⊆ U) {u : W → V} (hu : ContDiffOn ℝ ∞ u U) {t : ℝ} (ht : |t| ≤ 1)
    (hB : ∀ x ∈ B, ‖x‖ ≤ 2) {n : ℕ} {R : ℝ} (h : Below (n+1) B u R) :
    Below n B (fun x => (t,x,u x,fderiv ℝ u x)) (3+2*R) := by
  let I₁ : W →L[ℝ] ℝ × W × V × (W →L[ℝ] V) :=
    (ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp (ContinuousLinearMap.inl ℝ W _)
  let I₂ : V →L[ℝ] ℝ × W × V × (W →L[ℝ] V) :=
    (ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp
      ((ContinuousLinearMap.inr ℝ W _).comp (ContinuousLinearMap.inl ℝ V _))
  let I₃ : (W →L[ℝ] V) →L[ℝ] ℝ × W × V × (W →L[ℝ] V) :=
    (ContinuousLinearMap.inr ℝ ℝ (W × V × (W →L[ℝ] V))).comp
      ((ContinuousLinearMap.inr ℝ W _).comp (ContinuousLinearMap.inr ℝ V _))
  have n₁ : ‖I₁‖ ≤ 1 := I₁.opNorm_le_bound zero_le_one fun x => by
    change ‖((0 : ℝ),x,(0 : V),(0 : W →L[ℝ] V))‖ ≤ _
    simp [Prod.norm_def]
  have n₂ : ‖I₂‖ ≤ 1 := I₂.opNorm_le_bound zero_le_one fun x => by
    change ‖((0 : ℝ),(0 : W),x,(0 : W →L[ℝ] V))‖ ≤ _
    simp [Prod.norm_def]
  have n₃ : ‖I₃‖ ≤ 1 := I₃.opNorm_le_bound zero_le_one fun x => by
    change ‖((0 : ℝ),(0 : W),(0 : V),x)‖ ≤ _
    simp [Prod.norm_def]
  have h₀ : Below n B (fun x : W => (t,x,(0 : V),(0 : W →L[ℝ] V))) 3 := by
    intro j _ x hx
    rcases Nat.lt_or_ge 1 j with lt | ge
    · obtain ⟨j,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
      have e : fderiv ℝ (fun x : W => (t,x,(0 : V),(0 : W →L[ℝ] V))) = fun _ => I₁ := by
        funext x
        have : HasFDerivAt (fun x : W => (t,(0 : W),(0 : V),(0 : W →L[ℝ] V))+I₁ x) I₁ x :=
          I₁.hasFDerivAt.const_add _
        refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).fderiv
        change _ = (t,(0 : W),(0 : V),(0 : W →L[ℝ] V))+((0 : ℝ),x,(0 : V),(0 : W →L[ℝ] V))
        simp
      rw [← norm_iteratedFDeriv_fderiv,e,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
      simp
    · interval_cases j
      · rw [norm_iteratedFDeriv_zero]
        have := hB x hx
        have : ‖(t,x,(0 : V),(0 : W →L[ℝ] V))‖ ≤ max |t| ‖x‖ := by simp [Prod.norm_def]
        refine this.trans (max_le (by linarith) (by linarith))
      · rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]
        have : HasFDerivAt (fun x : W => (t,(0 : W),(0 : V),(0 : W →L[ℝ] V))+I₁ x) I₁ x :=
          I₁.hasFDerivAt.const_add _
        have e := (this.congr_of_eventuallyEq
          (f₁ := fun x : W => (t,x,(0 : V),(0 : W →L[ℝ] V))) (Eventually.of_forall fun x => by
            change _ = (t,(0 : W),(0 : V),(0 : W →L[ℝ] V))+((0 : ℝ),x,(0 : V),(0 : W →L[ℝ] V))
            simp)).fderiv
        rw [e]; linarith
  have s₀ : ContDiffOn ℝ ∞ (fun x : W => (t,x,(0 : V),(0 : W →L[ℝ] V))) U := by fun_prop
  have hd := (below_succ.mp h).2
  have sd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := hu.fderiv_of_isOpen oU (by norm_num)
  have b₂ := (h.mono (Nat.le_succ n) subset_rfl le_rfl).map oU hU I₂ hu
  have b₃ := hd.map oU hU I₃ sd
  have s₂ : ContDiffOn ℝ ∞ (fun x => I₂ (u x)) U := I₂.contDiff.comp_contDiffOn hu
  have s₃ : ContDiffOn ℝ ∞ (fun x => I₃ (fderiv ℝ u x)) U := I₃.contDiff.comp_contDiffOn sd
  have sum := (h₀.add oU hU s₀ s₂ b₂).add oU hU (s₀.add s₂) s₃ b₃
  intro j hj x hx
  have R0 := h.nonneg hx
  have e : (fun x => (t,x,u x,fderiv ℝ u x)) = fun x =>
      (t,x,(0 : V),(0 : W →L[ℝ] V))+I₂ (u x)+I₃ (fderiv ℝ u x) := by
    funext x
    change _ = (t,x,(0 : V),(0 : W →L[ℝ] V))+((0 : ℝ),(0 : W),u x,(0 : W →L[ℝ] V))+
      ((0 : ℝ),(0 : W),(0 : V),fderiv ℝ u x)
    simp
  rw [e]
  refine (sum j hj x hx).trans ?_
  have := mul_le_mul_of_nonneg_right n₂ R0
  have := mul_le_mul_of_nonneg_right n₃ R0
  linarith
end Compose

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Γ →* (V →L[ℝ] V)}

/-- An intermediate norm. -/
theorem between (σ : Γ →* (V →L[ℝ] V)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧
    ∀ u : N.sect σ, N.nm σ (k+1) u ≤ ε*N.nm σ (k+2) u+C*N.nm σ k u := by
  obtain ⟨A,A0,hA⟩ := N.lap_bound σ k
  obtain ⟨C,C0,hC⟩ := N.elliptic σ k (ε := ε/(A+1)) (by positivity)
  refine ⟨C,C0,fun u => (hC u).trans ?_⟩
  have Q0 : 0 ≤ N.nm σ (k+2) u := apply_nonneg _ _
  have h : ε/(A+1)*N.nm σ k (N.Lap σ u) ≤ ε*N.nm σ (k+2) u := by
    calc ε/(A+1)*N.nm σ k (N.Lap σ u) ≤ ε/(A+1)*(A*N.nm σ (k+2) u) := by
          have := hA u; gcongr
      _ = ε*(A/(A+1))*N.nm σ (k+2) u := by ring
      _ ≤ ε*1*N.nm σ (k+2) u := by
          have : A/(A+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          gcongr
      _ = _ := by ring
  linarith

/-- Pointwise convergence to zero is uniform under a uniform bound in the first seminorm. -/
theorem uniform (𝒰 : Filter ℕ) (w : ℕ → N.sect σ) {B : ℝ} (hB : ∀ m, N.nm σ 1 (w m) ≤ B)
    (h : ∀ p, Tendsto (fun m => (w m).1 p) 𝒰 (𝓝 0)) :
    Tendsto (fun m => N.nm σ 0 (w m)) 𝒰 (𝓝 0) := by
  rcases 𝒰.eq_or_neBot with rfl | ne
  · exact tendsto_bot
  have B0 : 0 ≤ B := by
    obtain ⟨m,-⟩ := (univ_mem : univ ∈ 𝒰) |> ne.nonempty_of_mem
    exact (apply_nonneg _ _).trans (hB m)
  refine squeeze_zero' (Eventually.of_forall fun m => apply_nonneg _ _)
    (g := fun m => N.nm σ 0 (w m)) (Eventually.of_forall fun m => le_rfl) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε/(3*(B+1))
  have pδ : 0 < δ := by positivity
  obtain ⟨t,ht,ct⟩ := (isCompact_closedBall (0 : W) 2).elim_nhds_subcover (fun x => ball x δ)
    fun x _ => ball_mem_nhds x pδ
  have near : ∀ᶠ m in 𝒰, ∀ i, ∀ x ∈ t, ‖(w m).1 (N.c i x)‖ ≤ ε/3 := by
    refine eventually_all.mpr fun i => (Finset.eventually_all t).mpr fun x _ => ?_
    have := (h (N.c i x)).norm
    rw [norm_zero] at this
    exact (this.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).mono fun m hm => hm.le
  filter_upwards [near] with m hm
  have b : N.nm σ 0 (w m) ≤ 2*ε/3 := by
    refine nm_le (by positivity) fun i => below_zero.mpr fun x hx => ?_
    obtain ⟨y,hy,xy⟩ := mem_iUnion₂.mp (ct hx)
    have yB := ht y hy
    have l := (convex_closedBall (0 : W) 2).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => (w m).1 (N.c i x)) (C := B)
      (fun z hz => (smooth_at isOpen_ball ((w m).2.1 i) (two_sub hz) 1).differentiableAt (by simp))
      (fun z hz => ((below_succ.mp (nm_spec (w m) 1 i)).2.point hz).trans (hB m)) yB hx
    have d : ‖x-y‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.mp xy).le
    calc ‖(w m).1 (N.c i x)‖ = ‖(w m).1 (N.c i y)+((w m).1 (N.c i x)-(w m).1 (N.c i y))‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖(w m).1 (N.c i y)‖+‖(w m).1 (N.c i x)-(w m).1 (N.c i y)‖ := norm_add_le _ _
      _ ≤ ε/3+B*δ := by
          have h₁ := hm i y hy
          have h₂ := l.trans (mul_le_mul_of_nonneg_left d B0)
          linarith
      _ ≤ ε/3+ε/3 := by
          have : B*δ = ε/3*(B/(B+1)) := by simp only [δ]; field_simp
          have h₁ : B/(B+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have : ε/3*(B/(B+1)) ≤ ε/3*1 := by gcongr
          linarith
      _ = 2*ε/3 := by ring
  rw [Real.dist_0_eq_abs,abs_of_nonneg (apply_nonneg _ _)]
  linarith

/-- A family bounded in all seminorms has a limit in all seminorms. -/
theorem compact_nm [FiniteDimensional ℝ V] (𝒰 : Ultrafilter ℕ) (u : ℕ → N.sect σ)
    (bd : ∀ k, ∃ M, ∀ m, N.nm σ k (u m) ≤ M) : ∃ v : N.sect σ,
      ∀ k, Tendsto (fun m => N.nm σ k (u m-v)) 𝒰 (𝓝 0) := by
  obtain ⟨v,hv,-⟩ := compact 𝒰 u bd
  have bd' : ∀ k, ∃ M, 0 ≤ M ∧ ∀ m, N.nm σ k (u m-v) ≤ M := fun k => by
    obtain ⟨M,hM⟩ := bd k
    refine ⟨|M|+N.nm σ k v,by positivity,fun m => (map_sub_le_add _ _ _).trans ?_⟩
    have := hM m; have := le_abs_self M; linarith
  refine ⟨v,fun k => ?_⟩
  induction k with
  | zero =>
    obtain ⟨B,-,hB⟩ := bd' 1
    refine uniform 𝒰 _ hB fun p => ?_
    have := (hv p).sub_const (v.1 p)
    rw [sub_self] at this
    exact this
  | succ k ih =>
    obtain ⟨B,B0,hB⟩ := bd' (k+2)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C,C0,hC⟩ := between (N := N) σ k (ε := ε/(3*(B+1))) (by positivity)
    have e := (Metric.tendsto_nhds.mp ih) (ε/(3*(C+1))) (by positivity)
    filter_upwards [e] with m hm
    rw [Real.dist_0_eq_abs,abs_of_nonneg (apply_nonneg _ _)] at hm ⊢
    have h₁ : ε/(3*(B+1))*N.nm σ (k+2) (u m-v) ≤ ε/3 := by
      calc _ ≤ ε/(3*(B+1))*(B+1) := by
            have := hB m
            gcongr; linarith
        _ = ε/3 := by field_simp
    have h₂ : C*N.nm σ k (u m-v) ≤ ε/3 := by
      calc _ ≤ (C+1)*(ε/(3*(C+1))) := by gcongr; linarith
        _ = ε/3 := by field_simp
    have := hC (u m-v)
    linarith

variable (N) in
/-- The value and the derivative in a chart. -/
def jet (u : X → V) (i : N.ι) (x : W) : V × (W →L[ℝ] V) :=
  (u (N.c i x),fderiv ℝ (fun z => u (N.c i z)) x)

theorem jet_smooth (u : N.sect σ) (i : N.ι) : ContDiffOn ℝ ∞ (N.jet u.1 i) (ball 0 4) :=
  (u.2.1 i).prodMk ((u.2.1 i).fderiv_of_isOpen isOpen_ball (by norm_num))

theorem jet_add (u v : N.sect σ) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.jet (u+v).1 i x = N.jet u.1 i x+N.jet v.1 i x :=
  Prod.ext rfl (fderiv_fun_add ((smooth_at isOpen_ball (u.2.1 i) hx 1).differentiableAt (by simp))
    ((smooth_at isOpen_ball (v.2.1 i) hx 1).differentiableAt (by simp)))

theorem jet_sub (u v : N.sect σ) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.jet (u-v).1 i x = N.jet u.1 i x-N.jet v.1 i x :=
  Prod.ext rfl (fderiv_fun_sub ((smooth_at isOpen_ball (u.2.1 i) hx 1).differentiableAt (by simp))
    ((smooth_at isOpen_ball (v.2.1 i) hx 1).differentiableAt (by simp)))

theorem jet_smul (s : ℝ) (u : N.sect σ) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) :
    N.jet (s • u).1 i x = s • N.jet u.1 i x :=
  Prod.ext rfl (fderiv_fun_const_smul
    ((smooth_at isOpen_ball (u.2.1 i) hx 1).differentiableAt (by simp)) s)

theorem jet_le (u : N.sect σ) (i : N.ι) {x : W} (hx : x ∈ closedBall (0 : W) 2) :
    ‖N.jet u.1 i x‖ ≤ N.nm σ 1 u := by
  have h := nm_spec u 1 i
  exact max_le (h.point hx) ((below_succ.mp h).2.point hx)

theorem nm_one_le {u : N.sect σ} {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ i, ∀ x ∈ closedBall (0 : W) 2, ‖N.jet u.1 i x‖ ≤ M) : N.nm σ 1 u ≤ M :=
  nm_le M0 fun i => below_succ.mpr ⟨fun x hx => (le_max_left _ _).trans (h i x hx),
    below_zero.mpr fun x hx => (le_max_right _ _).trans (h i x hx)⟩

variable (N σ) in
/-- A first order expression, smooth in the point, the value, the first
derivatives, and a parameter. -/
structure Semi where
  O : Set V
  isOpen : IsOpen O
  inv : ∀ g, ∀ v ∈ O, σ g v ∈ O
  F : N.ι → ℝ × W × V × (W →L[ℝ] V) → V
  smooth : ∀ i, ContDiffOn ℝ ∞ (F i) (univ ×ˢ (ball 0 4 ×ˢ (O ×ˢ univ)))
  val : ℝ → N.sect σ → N.sect σ
  chart : ∀ t u, (∀ p, u.1 p ∈ O) → ∀ i, ∀ x ∈ ball (0 : W) 4,
    (val t u).1 (N.c i x) = F i (t,x,N.jet u.1 i x)

/-- The values and first derivatives lie in a given set. -/
def Within (𝒦 : Set (V × (W →L[ℝ] V))) (u : N.sect σ) : Prop :=
  ∀ i, ∀ x ∈ closedBall (0 : W) 2, N.jet u.1 i x ∈ 𝒦

namespace Semi
variable (S : N.Semi σ)

/-- The domain of the expression. -/
def dom : Set (ℝ × W × V × (W →L[ℝ] V)) := univ ×ˢ (ball 0 4 ×ˢ (S.O ×ˢ univ))

theorem dom_open : IsOpen S.dom :=
  isOpen_univ.prod (isOpen_ball.prod (S.isOpen.prod isOpen_univ))

/-- A compact set of allowed values. -/
structure Range (𝒦 : Set (V × (W →L[ℝ] V))) : Prop where
  compact : IsCompact 𝒦
  sub : 𝒦 ⊆ S.O ×ˢ univ

variable {S} {𝒦 : Set (V × (W →L[ℝ] V))}

theorem Range.mem (h : S.Range 𝒦) {u : N.sect σ} (hu : Within 𝒦 u) (p : X) : u.1 p ∈ S.O := by
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  rw [u.2.2]
  exact S.inv g _ (h.sub (hu i x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)))).1

/-- The set of all arguments. -/
def args (𝒦 : Set (V × (W →L[ℝ] V))) : Set (ℝ × W × V × (W →L[ℝ] V)) :=
  Icc 0 1 ×ˢ (closedBall 0 2 ×ˢ 𝒦)

theorem Range.args_compact (h : S.Range 𝒦) : IsCompact (args 𝒦) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod h.compact)

theorem Range.args_sub (h : S.Range 𝒦) : args 𝒦 ⊆ S.dom := fun _ hz =>
  ⟨mem_univ _,two_sub hz.2.1,h.sub hz.2.2⟩

/-- The bounds with linear growth in the derivatives of top order. -/
theorem Range.tame (h : S.Range 𝒦) (n : ℕ) {m : ℝ} (m0 : 0 ≤ m) : ∃ C, 0 ≤ C ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : N.sect σ, Within 𝒦 u → N.nm σ (n+1) u ≤ m →
      N.nm σ (n+1) (S.val t u) ≤ C*(1+N.nm σ (n+2) u) := by
  choose M M1 hM using fun i => exists_below h.args_compact S.dom_open h.args_sub (S.smooth i) (n+1)
  choose C C0 hC using fun i => comp_tame (W := W) (ℝ × W × V × (W →L[ℝ] V)) V n
    (zero_le_one.trans (M1 i)) (by linarith : (1 : ℝ) ≤ 3+2*m)
  refine ⟨∑ i, C i*4,Finset.sum_nonneg fun i _ => by have := C0 i; positivity,
    fun t ht u hu bu => ?_⟩
  set Q := N.nm σ (n+2) u
  have Q0 : 0 ≤ Q := apply_nonneg _ _
  refine nm_le (mul_nonneg (Finset.sum_nonneg fun i _ => by have := C0 i; positivity)
    (by linarith)) fun i => ?_
  have t1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have x2 : ∀ x ∈ closedBall (0 : W) 2, ‖x‖ ≤ 2 := fun x hx => mem_closedBall_zero_iff.mp hx
  have mem := h.mem hu
  have b₁ := below_jet isOpen_ball two_sub (u.2.1 i) t1 x2 ((nm_spec u (n+1) i).mono le_rfl
    subset_rfl bu)
  have b₂ := below_jet isOpen_ball two_sub (u.2.1 i) t1 x2 (nm_spec u (n+2) i)
  have main := hC i isOpen_ball two_sub S.dom_open (S.smooth i) (A := args 𝒦)
    (φ := fun x => (t,x,N.jet u.1 i x))
    (contDiffOn_const.prodMk (contDiffOn_id.prodMk (jet_smooth u i)))
    (fun x hx => ⟨mem_univ _,hx,mem _,mem_univ _⟩) (fun x hx => ⟨ht,hx,hu i x hx⟩) (hM i) b₁ b₂
  refine (main.congr isOpen_ball two_sub fun x hx => S.chart t u mem i x hx).mono le_rfl
    subset_rfl ?_
  have c₁ : C i*4 ≤ ∑ i, C i*4 := Finset.single_le_sum (f := fun i => C i*4)
    (fun i _ => by have := C0 i; positivity) (Finset.mem_univ i)
  calc C i*(1+(3+2*Q)) ≤ C i*(4*(1+Q)) := mul_le_mul_of_nonneg_left (by linarith) (C0 i)
    _ = C i*4*(1+Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c₁ (by linarith)

/-- Solutions with bounded values and first derivatives are bounded in all orders. -/
theorem Range.regular (h : S.Range 𝒦) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ u : N.sect σ, Within 𝒦 u → N.Lap σ u = S.val t u → N.nm σ (n+1) u ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := h.compact.isBounded.exists_norm_le
    refine ⟨|C|,abs_nonneg _,fun t _ u hu _ => nm_one_le (abs_nonneg _) fun i x hx => ?_⟩
    exact (hC _ (hu i x hx)).trans (le_abs_self _)
  | succ n ih =>
    obtain ⟨m,m0,hm⟩ := ih
    obtain ⟨C,C0,hC⟩ := h.tame n m0
    obtain ⟨D,D0,hD⟩ := N.elliptic σ (n+1) (ε := 1/(2*(C+1))) (by positivity)
    refine ⟨2*(1+D*m),by positivity,fun t ht u hu e => ?_⟩
    have b := hm t ht u hu e
    have h₁ := hC t ht u hu b
    have h₂ := hD u
    rw [e] at h₂
    set Q := N.nm σ (n+2) u
    have Q0 : 0 ≤ Q := apply_nonneg _ _
    have h₃ : 1/(2*(C+1))*N.nm σ (n+1) (S.val t u) ≤ 1/2*(1+Q) := by
      calc _ ≤ 1/(2*(C+1))*(C*(1+Q)) := by gcongr
        _ = 1/2*(C/(C+1))*(1+Q) := by field_simp
        _ ≤ 1/2*1*(1+Q) := by
            have : C/(C+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            gcongr
        _ = _ := by ring
    have h₄ : D*N.nm σ (n+1) u ≤ D*m := mul_le_mul_of_nonneg_left b D0
    change N.nm σ (n+1+1) u ≤ _ at h₂
    change Q ≤ _
    change Q ≤ _ at h₂
    linarith

/-- The expression is continuous in the first derivatives. -/
theorem Range.tendsto (h : S.Range 𝒦) (𝒰 : Ultrafilter ℕ) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : ∀ m, t m ∈ Icc (0 : ℝ) 1) (lim : Tendsto t 𝒰 (𝓝 t₀)) {u : ℕ → N.sect σ} {v : N.sect σ}
    (hu : ∀ m, Within 𝒦 (u m)) (hv : Tendsto (fun m => N.nm σ 1 (u m-v)) 𝒰 (𝓝 0)) :
    Within 𝒦 v ∧ ∀ i, ∀ x ∈ closedBall (0 : W) 2,
      Tendsto (fun m => (S.val (t m) (u m)).1 (N.c i x)) 𝒰 (𝓝 ((S.val t₀ v).1 (N.c i x))) := by
  have j : ∀ i, ∀ x ∈ closedBall (0 : W) 2,
      Tendsto (fun m => N.jet (u m).1 i x) 𝒰 (𝓝 (N.jet v.1 i x)) := by
    intro i x hx
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun m => ?_) hv)
    rw [← jet_sub _ _ i (two_sub hx)]; exact jet_le _ i hx
  have wv : Within 𝒦 v := fun i x hx => h.compact.isClosed.mem_of_tendsto (j i x hx)
    (Eventually.of_forall fun m => hu m i x hx)
  have t0 : t₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall ht)
  refine ⟨wv,fun i x hx => ?_⟩
  simp only [fun m => S.chart (t m) (u m) (h.mem (hu m)) i x (two_sub hx),
    S.chart t₀ v (h.mem wv) i x (two_sub hx)]
  have c : ContinuousAt (S.F i) (t₀,x,N.jet v.1 i x) :=
    (S.smooth i).continuousOn.continuousAt (S.dom_open.mem_nhds
      (h.args_sub ⟨t0,hx,wv i x hx⟩))
  exact c.tendsto.comp (lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (j i x hx)))

/-- Limits of solutions. -/
theorem Range.limit [FiniteDimensional ℝ V] (h : S.Range 𝒦) (𝒰 : Ultrafilter ℕ) {t : ℕ → ℝ}
    {t₀ : ℝ} (ht : ∀ m, t m ∈ Icc (0 : ℝ) 1) (lim : Tendsto t 𝒰 (𝓝 t₀)) {u : ℕ → N.sect σ}
    (hu : ∀ m, Within 𝒦 (u m)) (eq : ∀ m, N.Lap σ (u m) = S.val (t m) (u m)) :
    ∃ v, Within 𝒦 v ∧ N.Lap σ v = S.val t₀ v ∧
      ∀ k, Tendsto (fun m => N.nm σ k (u m-v)) 𝒰 (𝓝 0) := by
  obtain ⟨v,hv⟩ := compact_nm 𝒰 u fun k => by
    obtain ⟨C,-,hC⟩ := h.regular k
    exact ⟨C,fun m => (nm_mono (Nat.le_succ k) _).trans (hC _ (ht m) _ (hu m) (eq m))⟩
  obtain ⟨wv,tv⟩ := h.tendsto 𝒰 ht lim hu (hv 1)
  refine ⟨v,wv,?_,hv⟩
  obtain ⟨A,A0,hA⟩ := N.lap_bound σ 0
  have l : Tendsto (fun m => N.nm σ 0 (N.Lap σ (u m)-N.Lap σ v)) 𝒰 (𝓝 0) := by
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun m => ?_) (by
      simpa using (hv 2).const_mul A)
    rw [← map_sub]; exact hA _
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have hx2 : x ∈ closedBall (0 : W) 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
  rw [(N.Lap σ v).2.2,(S.val t₀ v).2.2]
  refine congrArg _ (tendsto_nhds_unique (f := fun m => (N.Lap σ (u m)).1 (N.c i x)) (l := 𝒰)
    (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun m => ?_) l)) ?_)
  · exact (nm_spec (N.Lap σ (u m)-N.Lap σ v) 0 i).point hx2
  · simp only [eq]; exact tv i x hx2
end Semi
end Net

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
