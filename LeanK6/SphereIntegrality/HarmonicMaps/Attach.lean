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

public import LeanK6.SphereIntegrality.HarmonicMaps.Close

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # From the tangent map to the map

If the tangent map of a harmonic map at a vertex is split with a line, then
the lifted direct sum splits the map near the vertex (`split_near`): at a small
scale the hypotheses of the splitting theorem hold at all centres. -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory Filter Topology Metric

section Means
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {L : ℝ}

theorem Kernel.mean_congr {ρ : E → ℝ} (k : Kernel μ L ρ) {f g : E → ℝ} {x : E} {t : ℝ}
    (h : ∀ y, ‖y‖ ≤ 1 → f (x+t • y) = g (x+t • y)) : mean μ ρ t f x = mean μ ρ t g x :=
  integral_congr_ae (.of_forall fun y => by
    by_cases hy : ‖y‖ ≤ 1
    · simp only [h y hy]
    · simp only [k.supp y (not_le.mp hy), mul_zero])

theorem mean_div (ρ f : E → ℝ) (t c : ℝ) (x : E) : mean μ ρ t (fun y => f y/c) x = mean μ ρ t f x/c := by
  simp only [mean, ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)

theorem ball_step {x y : E} {t : ℝ} (t0 : 0 < t) (ht : ‖x‖+t ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+t • y‖ ≤ 1 := by
  have := norm_add_le x (t • y)
  rw [norm_smul, Real.norm_of_nonneg t0.le] at this
  nlinarith

variable [Nontrivial E]

theorem ker_joint {X : Type} [TopologicalSpace X] {τ : X → E →L[ℝ] E} (c : Continuous τ) (h : ∀ x, Near1 (τ x)) :
    Continuous fun p : X × E => ker μ (τ p.1) p.2 := by
  obtain ⟨C, C0, hC⟩ := bump_vary (E := E) μ
  have m : Continuous fun x => ∫ y, bump (τ x y) ∂μ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have z : Tendsto (fun x' => C*‖τ x'-τ x‖) (𝓝 x) (𝓝 0) := by
      have : Continuous fun x' => C*‖τ x'-τ x‖ := by fun_prop
      simpa using this.tendsto x
    exact squeeze_zero (fun _ => dist_nonneg) (fun x' => by rw [Real.dist_eq]; exact (hC _ _ (h x) (h x')).2) z
  have ev : Continuous fun p : X × E => τ p.1 p.2 := by fun_prop
  refine Continuous.mul (Continuous.inv₀ (m.comp continuous_fst) fun p => ?_) (bump_smooth.continuous.comp ev)
  obtain ⟨S, h₁, -⟩ := h p.1
  exact (mass_pos μ h₁).ne'

theorem small_scale {l : Filter ℕ} (hl : l ≤ atTop) (c : ℝ) {d : ℝ} (d0 : 0 < d) : ∀ᶠ i : ℕ in l, c*((i : ℝ)+1)⁻¹ ≤ d := by
  refine hl ?_
  have : Tendsto (fun i : ℕ => c*((i : ℝ)+1)⁻¹) atTop (𝓝 (c*0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul c
  rw [mul_zero] at this
  exact (this.eventually (ge_mem_nhds d0))
end Means

section Near
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] {η : Type} [Fintype η] (o : OrthonormalBasis η ℝ E)
  {K k : Type} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k] [ProperSpace K] [ProperSpace k]
  (r : Residue K k) {W : Type} [AddCommGroup W] [Module K W] {n : ℕ} (b₀ : Basis (Fin n) K W)
  {σ : E → E →L[ℝ] E} {w : E → ℝ} {R : ℝ} {u : E → Bld K W n}

theorem vol_cont {F : Submodule K W} {j : ℕ} (β : Basis (Fin j) K F) : Continuous (Bld.vol (n := n) β) :=
  (LipschitzWith.of_dist_le_mul (K := (j : NNReal)) fun x y => by rw [Real.dist_eq]; exact_mod_cast Bld.vol_lip β x y).continuous

/-- The volumes of blocks converge uniformly on a ball. -/
theorem vol_uniform {l : Filter ℕ} {ι : Type} [Fintype ι] {V : ι → Submodule K W} {κ : ι → ℕ}
    (β : ∀ a, Basis (Fin (κ a)) K (V a)) {G : ℕ × E → Bld K W n} {v : E → Bld K W n} (cv : Continuous v)
    (lim : ∀ x, Tendsto G (l ×ˢ 𝓝 x) (𝓝 (v x))) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ i in l, ∀ y ∈ closedBall (0 : E) 2, ∀ a, |Bld.vol (β a) (G (i, y))-Bld.vol (β a) (v y)| ≤ δ := by
  have loc (y : E) : ∀ᶠ q : ℕ × E in l ×ˢ 𝓝 y, ∀ a, |Bld.vol (β a) (G q)-Bld.vol (β a) (v q.2)| ≤ δ := by
    refine eventually_all.mpr fun a => ?_
    have t₁ : Tendsto (fun q : ℕ × E => Bld.vol (β a) (G q)) (l ×ˢ 𝓝 y) (𝓝 (Bld.vol (β a) (v y))) :=
      ((vol_cont (β a)).tendsto _).comp (lim y)
    have t₂ : Tendsto (fun q : ℕ × E => Bld.vol (β a) (v q.2)) (l ×ˢ 𝓝 y) (𝓝 (Bld.vol (β a) (v y))) :=
      (((vol_cont (β a)).comp cv).tendsto y).comp tendsto_snd
    have t := (t₁.sub t₂).abs
    rw [sub_self, abs_zero] at t
    exact t.eventually (ge_mem_nhds δ0)
  have m := (isCompact_closedBall (0 : E) 2).mem_prod_nhdsSet_of_forall fun y _ => loc y
  obtain ⟨t₁, h₁, t₂, h₂, sub⟩ := mem_prod_iff.mp m
  filter_upwards [h₁] with i hi y hy
  exact sub (Set.mk_mem_prod hi (subset_of_mem_nhdsSet h₂ hy))

theorem unit_scale (r : Residue K k) {x : Bld K W n} (hx : dist x (Bld.pt b₀ 0) ≤ min 1 (r.ε/(n+1))) :
    n*dist x (Bld.pt b₀ 0) ≤ r.ε ∧ dist x (Bld.pt b₀ 0) ≤ r.ε := by
  have a := (le_div_iff₀ (by positivity)).mp (hx.trans (min_le_right _ _))
  have d : 0 ≤ dist x (Bld.pt b₀ 0) := dist_nonneg
  have : 0 ≤ (n : ℝ)*dist x (Bld.pt b₀ 0) := by positivity
  constructor <;> linarith

theorem scale_pos (r : Residue K k) : 0 < min 1 (r.ε/((n : ℝ)+1)) := lt_min one_pos (div_pos r.pos (by positivity))

/-- The tangent map has volume zero. -/
theorem vol_limit {M : ℝ} (hM : ∀ x x', dist (u x) (u x') ≤ M*‖x-x'‖) (centre : u 0 = Bld.pt b₀ 0)
    (vol : ∀ x, lvol b₀ (u x).val = 0) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {v : E → Bld k (Fin n → k) n}
    (lim : ∀ x, Tendsto (fun q : ℕ × E => Bld.dilate ((q.1 : ℝ)+1) (r.map b₀ (u (((q.1 : ℝ)+1)⁻¹ • q.2)))) (l ×ˢ 𝓝 x) (𝓝 (v x)))
    (y : E) : lvol (Pi.basisFun k (Fin n)) (v y).val = 0 := by
  let e₀ := Pi.basisFun k (Fin n)
  let G (q : ℕ × E) := Bld.dilate ((q.1 : ℝ)+1) (r.map b₀ (u (((q.1 : ℝ)+1)⁻¹ • q.2)))
  have t : Tendsto (fun i : ℕ => lvol e₀ (G (i, ((i : ℝ)+1)⁻¹ • ((i : ℝ)+1) • y)).val) l (𝓝 (lvol e₀ (v y).val)) := by
    have t₀ : Tendsto (fun i : ℕ => (i, ((i : ℝ)+1)⁻¹ • ((i : ℝ)+1) • y)) l (l ×ˢ 𝓝 y) := by
      refine tendsto_id.prodMk (tendsto_const_nhds.congr fun i => ?_)
      rw [inv_smul_smul₀ (by positivity)]
    exact ((lvol_cont e₀).tendsto _).comp ((lim y).comp t₀)
  refine tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds ?_
  filter_upwards [small_scale hl (M*‖y‖) (scale_pos r)] with i hi
  have d : dist (u (((i : ℝ)+1)⁻¹ • y)) (Bld.pt b₀ 0) ≤ min 1 (r.ε/(n+1)) := by
    rw [← centre]
    refine (hM _ _).trans (le_trans (le_of_eq ?_) hi)
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  rw [inv_smul_smul₀ (by positivity)]
  simp only [G]
  rw [lvol_dilate r.triv (by positivity), r.map_lvol b₀ e₀ (unit_scale b₀ r d).2, vol, mul_zero]

set_option maxHeartbeats 1000000 in
/-- A map whose tangent map at a vertex is split with a line is split near the vertex. -/
theorem split_near (geo : Geo μ o σ w R) (h : HMap μ o σ w R u) (centre : u 0 = Bld.pt b₀ 0)
    (vol : ∀ x, lvol b₀ (u x).val = 0) {Λ : ℝ} (Λ0 : 0 < Λ) (loc : LocLip u Λ) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {v : E → Bld k (Fin n → k) n}
    (lim : ∀ x, Tendsto (fun q : ℕ × E => Bld.dilate ((q.1 : ℝ)+1) (r.map b₀ (u (((q.1 : ℝ)+1)⁻¹ • q.2)))) (l ×ˢ 𝓝 x) (𝓝 (v x)))
    (lipv : ∀ x x', dist (v x) (v x') ≤ Λ*‖x-x'‖) {e : E} (he : ‖e‖ = 1) (line : Lined v Λ e) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ),
      Nontrivial ι ∧ (∀ a, 0 < κ a) ∧ ∃ R' > 0, ∀ x ∈ ball (0 : E) R', Along hV κ (u x) := by
  obtain ⟨ι, fι, dι, V, hV, κ, β, z, ℓ, inj, nt, κ0, sp, al, af, ℓe, ℓs⟩ := line
  obtain ⟨V', hV', β', eqn, hvol⟩ := r.lift_sum b₀ hV β
  refine ⟨ι, fι, dι, V', hV', κ, nt, κ0, ?_⟩
  obtain ⟨T, C₁, ρ₀, cT, nearT, C₁0, ρ0, ρR, lT, smean⟩ := scaled_mean μ o geo h
  obtain ⟨L, L0, hker⟩ := ker_kernel (E := E) μ
  obtain ⟨Cv, Cv0, hv⟩ := ker_vary (E := E) μ
  obtain ⟨Cb, Cb0, hb⟩ := mean_ball (E := E) μ
  obtain ⟨M, M0, hM⟩ := h.lip
  let k₀ : ℝ := ∑ a, (κ a : ℝ)
  have k₀0 : 0 ≤ k₀ := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have k₀a (a) : (κ a : ℝ) ≤ k₀ := single_le_sum (f := fun a => (κ a : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ a)
  let B : ℝ := k₀*(Λ+1)+∑ a, ‖ℓ a‖
  have B0 : 0 ≤ B := add_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨δ, δ0, split⟩ := splitting b₀ 1 hV' β' inj μ he L0 Cb0 B0
  -- the Lipschitz constant near the vertex
  obtain ⟨r₁, r₁0, hr₁⟩ := loc.1 (min δ 1) (lt_min δ0 one_pos)
  let G (q : ℕ × E) := Bld.dilate ((q.1 : ℝ)+1) (r.map b₀ (u (((q.1 : ℝ)+1)⁻¹ • q.2)))
  have cv : Continuous v := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => by
    rw [dist_eq_norm, Real.coe_toNNReal _ Λ0.le]; exact lipv x y).continuous
  have app := vol_uniform β cv lim δ0
  let e₀ := Pi.basisFun k (Fin n)
  have small (i : ℕ) (hi : 2*M*((i : ℝ)+1)⁻¹ ≤ min 1 (r.ε/(n+1))) (y : E) (hy : ‖y‖ ≤ 2) :
      dist (u (((i : ℝ)+1)⁻¹ • y)) (Bld.pt b₀ 0) ≤ min 1 (r.ε/(n+1)) := by
    rw [← centre]
    refine (hM _ _).trans (le_trans ?_ hi)
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : 0 ≤ M*((i : ℝ)+1)⁻¹ := by positivity
    nlinarith
  have ε0 : 0 < min 1 (r.ε/((n : ℝ)+1)) := scale_pos r
  have vol0 := vol_limit r b₀ hM centre vol hl lim
  have sum0 (y : E) : ∑ a, Bld.vol (β a) (v y) = 0 := by
    obtain ⟨y', w', hw⟩ := al y
    have a := vol_total hV β y' w'
    rw [← hw, lvol_same (triv_same r.triv e₀ _), vol0] at a
    exact a
  obtain ⟨i, app, c₁, c₂, c₃, c₄, c₅, c₆⟩ := (app.and <| (small_scale hl (2*M) ε0).and <| (small_scale hl C₁ one_pos).and <|
    (small_scale hl 2 ρ0).and <| (small_scale hl 4 r₁0).and <| (small_scale hl (Cv*C₁) δ0).and <|
      small_scale hl (C₁*(k₀*(Λ+1))) δ0).exists
  let s : ℝ := ((i : ℝ)+1)⁻¹
  have s0 : 0 < s := by positivity
  have si : (i : ℝ)+1 = s⁻¹ := (inv_inv _).symm
  refine ⟨s, s0, fun x₀ hx₀ => ?_⟩
  -- the centre
  let p : E := s⁻¹ • x₀
  have hp : ‖p‖ ≤ 1 := by
    rw [mem_ball_zero_iff] at hx₀
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ s0, mul_one]
    exact hx₀.le
  let g (x : E) : E := s • (p+x)
  let q : E → E := HMap.retr 1
  have q1 {x : E} (hx : ‖x‖ ≤ 1) : q x = x := HMap.retr_in one_pos hx
  have nq (x : E) : ‖q x‖ ≤ 1 := HMap.retr_norm one_pos x
  have cq : Continuous q := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact HMap.retr_lip one_pos x y).continuous
  let N (x : E) : Bld K W n := u (g (q x))
  have cN : Continuous N := h.cont.comp (by fun_prop)
  have two {x : E} (hx : ‖x‖ ≤ 1) : ‖p+x‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have dN (x) : dist (N x) (Bld.pt b₀ 0) ≤ min 1 (r.ε/(n+1)) := small i c₁ _ (two (nq x))
  have lN {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : dist (u (g x)) (u (g y)) ≤ (Λ+min δ 1)*(s*‖x-y‖) := by
    have inb {x : E} (hx : ‖x‖ ≤ 1) : g x ∈ ball (0 : E) r₁ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg s0.le]
      have := mul_le_mul_of_nonneg_left (two hx) s0.le
      have c₄ : 4*s ≤ r₁ := c₄
      linarith
    refine (hr₁ _ (inb hx) _ (inb hy)).trans_eq ?_
    rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg s0.le]
  have vN {x : E} (hx : ‖x‖ ≤ 1) (a) : |Bld.vol (β' a) (u (g x))/s-Bld.vol (β a) (v (p+x))| ≤ δ := by
    have a₁ := app (p+x) (mem_closedBall_zero_iff.mpr (two hx)) a
    have e₁ := unit_scale b₀ r (small i c₁ _ (two hx))
    have e₂ : Bld.vol (β' a) (u (g x)) = Bld.vol (β a) (r.map b₀ (u (g x))) := hvol _ e₁.1 e₁.2 a
    rw [Bld.vol_dilate r.triv _ (by positivity)] at a₁
    rw [e₂, div_eq_inv_mul, ← si]
    exact a₁
  have vv (a x) : Bld.vol (β a) (v (p+x)) = Bld.vol (β a) (v p)+ℓ a x := by
    have a₁ : Bld.vol (β a) (v (p+x)) = Bld.vol (β a) (v 0)+ℓ a (p+x) := af a (p+x)
    have a₂ : Bld.vol (β a) (v p) = Bld.vol (β a) (v 0)+ℓ a p := af a p
    rw [a₁, a₂, map_add]; ring
  have dl (a) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      |Bld.vol (β' a) (u (g y))-Bld.vol (β' a) (u (g x))| ≤ κ a*(Λ+1)*s*‖y-x‖ := by
    refine (Bld.vol_lip (β' a) _ _).trans ?_
    have a₁ := (lN hy hx).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right δ 1] : Λ+min δ 1 ≤ Λ+1) (by positivity))
    refine (mul_le_mul_of_nonneg_left a₁ (Nat.cast_nonneg _)).trans_eq (by ring)
  have cm (x) : Kernel μ L (ker μ (T (g x))) := by
    obtain ⟨S, h₁, h₂, n₁, n₂⟩ := nearT (g x)
    exact hker _ S h₁ h₂ n₁ n₂
  let J := (hV'.collectedBasis β').indexEquiv b₀
  have total (x : E) : lvol (hV'.collectedBasis β') (N x).val = 0 := by rw [lvol_same eqn, vol]
  have fin := split (fun x => ker μ (T (g x))) cm s s0 (fun x => (N x).val) (fun a x => Bld.vol (β a) (v (p+x)))
    (ker_joint (cT.comp (by fun_prop)) fun x => nearT _) (fun x x' hx hx' => ?_) (fun x _ => ?_)
    (fun x => Bld.near_of b₀ _ ((dN x).trans (min_le_left _ _))) (fun v => (val_cont v).comp cN)
    (fun a => (vol_cont (β' a)).comp cN) total (fun a => (vol_cont (β a)).comp (cv.comp (by fun_prop))) (fun x => sum0 _)
    (fun a x t => ?_) (fun x t t0 hx hx' => ?_) (fun a x hx => ?_) (fun a x y hx hy => ?_) (fun a x t t0 ht => ?_)
    fun x t t0 ht => ?_
  · obtain ⟨y, w', hw⟩ := fin
    refine ⟨y, w', ?_⟩
    rw [← hw]
    simp only [N, g, p, q1 (x := 0) (by simp), add_zero, smul_inv_smul₀ s0.ne']
  · refine (hv _ _ (nearT _) (nearT _)).trans ?_
    have a₁ := lT (g x') (g x)
    rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg s0.le] at a₁
    calc Cv*‖T (g x')-T (g x)‖ ≤ Cv*(C₁*(s*‖x'-x‖)) := mul_le_mul_of_nonneg_left a₁ Cv0
      _ = Cv*C₁*s*‖x'-x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c₅ (norm_nonneg _)
  · obtain ⟨B, w₁, -, h₁, -, -⟩ := sigma_pair J (N x) (N x)
    exact ⟨B, w₁, h₁⟩
  · simp only [vv, map_add, map_smul, smul_eq_mul, ℓe]; ring
  · obtain ⟨B, w₁, w₂, h₁, h₂, h₃⟩ := sigma_pair J (N x) (N (x+t • e))
    refine ⟨B, w₁, w₂, h₁, h₂, ?_⟩
    rw [h₃, sp]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    simp only [N, q1 hx, q1 hx']
    refine (lN hx hx').trans ?_
    rw [sub_add_cancel_left, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg t0.le]
    have : 0 ≤ s*t := by positivity
    nlinarith [min_le_left δ 1]
  · have := vN hx a
    simp only [N, q1 hx]
    exact this
  · simp only [N, q1 hx, q1 hy]
    change |(Bld.vol (β' a) (u (g y))/s-Bld.vol (β a) (v (p+y)))-(Bld.vol (β' a) (u (g x))/s-Bld.vol (β a) (v (p+x)))| ≤ _
    have e₁ : (Bld.vol (β' a) (u (g y))/s-Bld.vol (β a) (v (p+y)))-(Bld.vol (β' a) (u (g x))/s-Bld.vol (β a) (v (p+x))) =
        (Bld.vol (β' a) (u (g y))-Bld.vol (β' a) (u (g x)))/s-ℓ a (y-x) := by rw [vv, vv, map_sub]; ring
    rw [e₁]
    refine (abs_sub _ _).trans ?_
    have a₁ : |(Bld.vol (β' a) (u (g y))-Bld.vol (β' a) (u (g x)))/s| ≤ k₀*(Λ+1)*‖y-x‖ := by
      rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]
      refine (dl a hx hy).trans ?_
      have : 0 ≤ (Λ+1)*s*‖y-x‖ := by positivity
      nlinarith [k₀a a]
    have a₂ : |ℓ a (y-x)| ≤ (∑ a, ‖ℓ a‖)*‖y-x‖ := ((ℓ a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (f := fun a => ‖ℓ a‖) (fun _ _ => norm_nonneg _) (mem_univ a)) (norm_nonneg _))
    calc _ ≤ _ := add_le_add a₁ a₂
      _ = _ := by ring
  · have hx : ‖x‖ ≤ 1 := by linarith
    have m := smean (Bld.vol (β' a)) (test_vol _) s (κ a*(Λ+1)*s) p x t s0 c₂ c₃ (by positivity) hp t0 ht fun z hz => dl a hx hz
    have cg : mean μ (ker μ (T (g x))) t (fun x => bvol β' (N x).val a/s-Bld.vol (β a) (v (p+x))) x =
        mean μ (ker μ (T (g x))) t (fun z => Bld.vol (β' a) (u (g z))) x/s-Bld.vol (β a) (v (p+x)) := by
      refine ((cm x).mean_sub (v := fun x => Bld.vol (β' a) (N x)/s) (w := fun x => Bld.vol (β a) (v (p+x)))
        (((vol_cont (β' a)).comp cN).div_const s) ((vol_cont (β a)).comp (cv.comp (by fun_prop))) t x).trans ?_
      congr 1
      · rw [← mean_div]
        refine (cm x).mean_congr fun y hy => ?_
        simp only [N, q1 (ball_step t0 ht hy)]
      · simp only [vv]
        exact mean_affine μ (cm x) (ℓ a) _ t x
    rw [cg]
    simp only [N, q1 hx]
    change Bld.vol (β' a) (u (g x))/s-_ ≤ _
    have d : Bld.vol (β' a) (u (g x))/s ≤ mean μ (ker μ (T (g x))) t (fun z => Bld.vol (β' a) (u (g z))) x/s+δ*t^2 := by
      rw [div_le_iff₀ s0, add_mul, div_mul_cancel₀ _ s0.ne']
      refine m.trans (add_le_add_right ?_ _)
      have a₁ : C₁*(κ a*(Λ+1))*s ≤ δ := le_trans (by gcongr; exact k₀a a) c₆
      have : 0 ≤ s*t^2 := by positivity
      nlinarith
    linarith
  · have hx : ‖x‖ ≤ 1 := by linarith
    let F (y : Bld K W n) : ℝ := ∑ a, Bld.vol (β' a) y
    have hF : Test F := test_sum fun a => test_vol _
    have eF (x : E) : defect hV' β' (N x).val = F (N x) := by rw [defect, total, sub_zero]; rfl
    have cF : Continuous fun x => F (N x) := continuous_finsetSum _ fun a _ => (vol_cont (β' a)).comp cN
    have F0 (x : E) : 0 ≤ F (N x) := by
      obtain ⟨B, w₁, -, h₁, -, -⟩ := sigma_pair J (N x) (N x)
      rw [← eF, h₁]
      exact defect_nonneg hV' β' B w₁
    simp only [eF]
    have m := smean F hF s (k₀*(Λ+1)*s) p x t s0 c₂ c₃ (by positivity) hp t0 ht fun z hz => by
      simp only [F, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => dl a hx hz).trans_eq ?_)
      rw [← sum_mul, ← sum_mul, ← sum_mul]
    have cg : mean μ (ker μ (T (g x))) t (fun z => F (u (g z))) x = mean μ (ker μ (T (g x))) t (fun z => F (N z)) x :=
      (cm x).mean_congr fun y hy => by simp only [N, q1 (ball_step t0 ht hy)]
    have b := hb (T (g x)) (nearT _) (fun z => F (N z)) cF F0 x t t0
    have m' : F (N x) ≤ mean μ (ker μ (T (g x))) t (fun z => F (N z)) x+s*δ*t^2 := by
      rw [← cg]
      simp only [N, q1 hx]
      refine m.trans (add_le_add_right ?_ _)
      have : 0 ≤ s*t^2 := by positivity
      have c₆ : C₁*(k₀*(Λ+1))*s ≤ δ := c₆
      nlinarith
    have V0 : 0 ≤ μ.real (closedBall x t) := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right m' V0]
end Near
end HarmonicMaps
