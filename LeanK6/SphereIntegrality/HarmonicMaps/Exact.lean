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

public import LeanK6.SphereIntegrality.HarmonicMaps.Core

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # A segment of the largest speed

Near a point where a harmonic map is split, its distances are those of the
volumes of the blocks up to small errors. If the Lipschitz constant is almost
attained by short pairs near this point, then it is attained by a segment
(`exact_split`), because the volumes are harmonic. -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] {η : Type} [Fintype η]
  (o : OrthonormalBasis η ℝ E)

/-- The case of a harmonic map to a Euclidean space. -/
theorem exact_dir {ι : Type*} [Fintype ι] {T : E → EuclideanSpace ℝ ι} {D : E → E → ℝ} {A Λ R : ℝ} (A0 : 0 ≤ A)
    (hA : ∀ z z', ‖T z-T z'‖ ≤ A*‖z-z'‖) (Λ0 : 0 < Λ) (R0 : 0 < R) {y : E}
    (low : ∀ z ∈ ball y R, ∀ z' ∈ ball y R, ‖T z-T z'‖ ≤ D z z') (up : ∀ z z', D z z' ≤ Λ*‖z-z'‖)
    (harm : ∀ q, WSub μ o (ball y R) fun x => ⟪q, T x⟫)
    (form : ∀ ε > 0, ∃ r > 0, ∀ z ∈ ball y r, ∀ z' ∈ ball y r, D z z'^2 ≤ ‖T z-T z'‖^2+(ε*‖z-z'‖)^2)
    (at₀ : ∀ r > 0, ∀ ε > 0, ∃ z h, ‖z-y‖ < r ∧ h ≠ 0 ∧ ‖h‖ < r ∧ (Λ-ε)*‖h‖ ≤ D z (z+h)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ r > 0, ∀ s ∈ Set.Icc 0 r, D y (y+s • e) = Λ*s := by
  have lipq (q : EuclideanSpace ℝ ι) (z z' : E) : |⟪q, T z⟫-⟪q, T z'⟫| ≤ ‖q‖*‖T z-T z'‖ := by
    rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
  have lipA (q : EuclideanSpace ℝ ι) (z z' : E) : |⟪q, T z⟫-⟪q, T z'⟫| ≤ ‖q‖*A*‖z-z'‖ := by
    rw [mul_assoc]
    exact (lipq q z z').trans (mul_le_mul_of_nonneg_left (hA z z') (norm_nonneg _))
  have harm' (q : EuclideanSpace ℝ ι) : WSub μ o (ball y R) fun x => -⟪q, T x⟫ := by
    have := harm (-q)
    simpa only [inner_neg_left] using this
  have sm : ContDiffOn ℝ ∞ T (ball y R) := by
    classical
    refine contDiffOn_euclidean.mpr fun i => ?_
    have := weyl μ o (by positivity) (lipA (EuclideanSpace.single i 1)) isOpen_ball (harm _) (harm' _)
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using this
  have cd : ContDiffAt ℝ ∞ T y := sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self R0))
  let L := fderiv ℝ T y
  have st : HasStrictFDerivAt T L y := cd.hasStrictFDerivAt (cd.differentiableAt (by simp)).hasFDerivAt (by simp)
  -- the direction of the largest derivative
  obtain ⟨e, he, max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (f := fun e => ‖L e‖) (by fun_prop)
  have ne : ‖e‖ = 1 := by simpa using he
  have le (h : E) : ‖L h‖ ≤ ‖L e‖*‖h‖ := by
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    have p := norm_pos_iff.mpr h0
    have := max (a := ‖h‖⁻¹ • h) (by simp [norm_smul, p.ne'])
    simp only [Set.mem_ofPred_eq, map_smul, norm_smul, norm_inv, norm_norm] at this
    rwa [inv_mul_le_iff₀ p, mul_comm] at this
  have m0 : 0 ≤ ‖L e‖ := norm_nonneg _
  have ge : Λ ≤ ‖L e‖ := by
    by_contra! no
    let ε := (Λ-‖L e‖)/4
    have ε0 : 0 < ε := by simp only [ε]; linarith
    obtain ⟨r₁, r₁0, h₁⟩ := form ε ε0
    have h₂ := st.isLittleO.def ε0
    obtain ⟨r₂, r₂0, h₂⟩ := Metric.eventually_nhds_iff_ball.mp h₂
    obtain ⟨z, h, hz, h0, hh, big⟩ := at₀ (min r₁ r₂/2) (by positivity) ε ε0
    have p := norm_pos_iff.mpr h0
    have z₁ : dist z y < min r₁ r₂ := by rw [dist_eq_norm]; linarith [lt_min r₁0 r₂0]
    have z₂ : dist (z+h) y < min r₁ r₂ := by
      rw [dist_eq_norm, add_sub_right_comm]
      linarith [norm_add_le (z-y) h]
    have a₁ := h₁ z (z₁.trans_le (min_le_left _ _)) (z+h) (z₂.trans_le (min_le_left _ _))
    have a₂ := h₂ (z, z+h) (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (z₁.trans_le (min_le_right _ _)) (z₂.trans_le (min_le_right _ _)))
    simp only [sub_add_cancel_left, norm_neg, map_neg] at a₁ a₂
    have a₃ : ‖T z-T (z+h)‖ ≤ (‖L e‖+ε)*‖h‖ := by
      have := norm_add_le (T z-T (z+h)- -L h) (-L h)
      rw [sub_add_cancel, norm_neg] at this
      linarith [le h]
    have Λε : 0 ≤ Λ-ε := by simp only [ε]; linarith
    have b₁ : ((Λ-ε)*‖h‖)^2 ≤ ((‖L e‖+ε)*‖h‖)^2+(ε*‖h‖)^2 :=
      (pow_le_pow_left₀ (by positivity) big 2).trans
        (a₁.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) a₃ 2) _))
    have b₂ : (Λ-ε)^2 ≤ (‖L e‖+ε)^2+ε^2 := by
      have : (Λ-ε)^2*‖h‖^2 ≤ ((‖L e‖+ε)^2+ε^2)*‖h‖^2 := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have : Λ = ‖L e‖+4*ε := by simp only [ε]; ring
    rw [this] at b₂
    nlinarith [mul_nonneg m0 ε0.le, mul_pos ε0 ε0]
  have near : ball y R ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_self R0)
  have lu : ‖L e‖ ≤ Λ := by
    have : ‖L‖ ≤ Λ := norm_fderiv_le_of_lip' ℝ Λ0.le (by
      filter_upwards [near] with z hz using (low z hz y (mem_ball_self R0)).trans (up z y))
    have := L.le_of_opNorm_le this e
    rwa [ne, mul_one] at this
  have eq : ‖L e‖ = Λ := le_antisymm lu ge
  let q := Λ⁻¹ • L e
  have nq : ‖q‖ = 1 := by
    rw [norm_smul, eq, norm_inv, Real.norm_of_nonneg Λ0.le, inv_mul_cancel₀ Λ0.ne']
  have dq : fderiv ℝ (fun x => ⟪q, T x⟫) y e = Λ := by
    have := ((innerSL ℝ q).hasFDerivAt.comp y st.hasFDerivAt).fderiv
    have h : (⇑(innerSL ℝ q) ∘ T) = fun x => ⟪q, T x⟫ := rfl
    rw [h] at this
    rw [this]
    change ⟪q, L e⟫ = Λ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, eq]
    field_simp
  obtain ⟨r, r0, hr⟩ := harm_line μ o (f := fun x => ⟪q, T x⟫) (by positivity) (lipA q) Λ0.le R0
    (fun z hz z' hz' => (lipq q z z').trans (by rw [nq, one_mul]; exact (low z hz z' hz').trans (up z z')))
    (harm q) (harm' q) ne dq
  refine ⟨e, ne, min r (R/2), by positivity, fun s hs => le_antisymm ?_ ?_⟩
  · have := up y (y+s • e)
    rwa [sub_add_cancel_left, norm_neg, norm_smul, ne, mul_one, Real.norm_of_nonneg hs.1] at this
  · have mem : y+s • e ∈ ball y R := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, ne, mul_one, Real.norm_of_nonneg hs.1]
      linarith [hs.2.trans (min_le_right _ _)]
    have a := hr s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have := (le_abs_self _).trans (lipq q (y+s • e) y)
    rw [nq, one_mul, norm_sub_rev] at this
    linarith [low y (mem_ball_self R0) _ mem]

/-- Being subharmonic only depends on the values on the set. -/
theorem WSub.congr {U : Set E} {f g : E → ℝ} (h : WSub μ o U f) (e : ∀ x ∈ U, f x = g x) : WSub μ o U g :=
  fun ψ s c t p => by
  have := h ψ s c t p
  refine this.trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  by_cases hz : z ∈ tsupport ψ
  · simp only [e z (t hz)]
  · have z0 : LeanK6.PeriodMaps.Harmonic.Elliptic.hess ψ z = 0 := by
      have h₁ : ψ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have h₂ : fderiv ℝ ψ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h₁.eventually_nhds] with w hw
        rw [Filter.EventuallyEq.fderiv_eq hw]; simp
      rw [LeanK6.PeriodMaps.Harmonic.Elliptic.hess, h₂.fderiv_eq]; simp
    simp only [z0, _root_.zero_apply, sum_const_zero, zero_mul, mul_zero]

theorem WSub.scale {U : Set E} {f : E → ℝ} (h : WSub μ o U f) {c : ℝ} (c0 : 0 ≤ c) : WSub μ o U fun x => c*f x :=
  fun ψ s k t p => by
  simp only [mul_assoc]
  rw [integral_const_mul]
  exact mul_nonneg c0 (h ψ s k t p)

/-- Combinations of harmonic functions are harmonic. -/
theorem WSub.comb {ι : Type*} [Fintype ι] {U : Set E} {f : ι → E → ℝ} (cf : ∀ a, Continuous (f a))
    (h : ∀ a, WSub μ o U (f a)) (h' : ∀ a, WSub μ o U fun x => -f a x) (c : ι → ℝ) :
    WSub μ o U fun x => ∑ a, c a*f a x := by
  have := WSub.sum μ o univ (f := fun a x => c a*f a x) (U := U) (fun a => (cf a).const_mul _) (fun a => ?_) 0
  · simpa only [add_zero] using this
  rcases le_total 0 (c a) with p | p
  · exact (h a).scale μ o p
  · have := (h' a).scale μ o (neg_nonneg.mpr p)
    simpa only [neg_mul_neg] using this

section Split
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

/-- The distance in the coordinates of a basis with any index type. -/
theorem dist_index {J : Type*} [Fintype J] (B : Basis J K W) {x x' : Bld K W n} {s s' : J → ℝ} (h : x.val = wnorm B s)
    (h' : x'.val = wnorm B s') : dist x x'^2 = ∑ i, (s' i-s i)^2 := by
  obtain ⟨b, -⟩ := x.2
  let σ : J ≃ Fin n := B.indexEquiv b
  have re (s : J → ℝ) : wnorm B s = wnorm (B.reindex σ) (s ∘ σ.symm) := by
    funext v
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply]
    exact (σ.symm.iSup_comp (g := fun i => ‖B.repr v i‖*Real.exp (s i))).symm
  have e : x = Bld.pt (B.reindex σ) (s ∘ σ.symm) := Subtype.ext (h.trans (re s))
  have e' : x' = Bld.pt (B.reindex σ) (s' ∘ σ.symm) := Subtype.ext (h'.trans (re s'))
  rw [e, e', Bld.dist_sq]
  exact σ.symm.sum_comp fun i => (s' i-s i)^2

/-- Volumes for two bases differ by a constant. -/
theorem lvol_change {J : Type*} [Fintype J] [DecidableEq J] (β₀ : Basis (Fin n) K W) (β : Basis J K W) :
    ∃ C : ℝ, ∀ x : Bld K W n, lvol β x.val = lvol β₀ x.val+C := by
  let σ : J ≃ Fin n := β.indexEquiv β₀
  refine ⟨-Real.log ‖β.det (β₀.reindex σ.symm)‖, fun x => ?_⟩
  obtain ⟨b, u, h⟩ := x.2
  have r : wnorm b u = wnorm (b.reindex σ.symm) (u ∘ σ) := by
    funext w
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply, Equiv.symm_symm]
    exact (σ.iSup_comp (g := fun i => ‖b.repr w i‖*Real.exp (u i))).symm
  have d : β₀.det b = (β₀.reindex σ.symm).det (b.reindex σ.symm) := by
    rw [Basis.det_reindex]
    congr 1
    funext i; simp
  rw [h, lvol_eq, r, lvol_eq, det_chain _ (β₀.reindex σ.symm), norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (det_ne _ _)) (norm_ne_zero_iff.mpr (det_ne _ _)), ← d]
  have := σ.sum_comp u
  simp only [Function.comp_apply, this]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}

/-- The norm is split by the direct sum. -/
def Along (κ : ι → ℕ) (x : Bld K W n) : Prop :=
  ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ), x.val = wnorm (hV.collectedBasis y) w

theorem coll_congr (y e : ∀ a, Basis (Fin (κ a)) K (V a)) (w s : (Σ a, Fin (κ a)) → ℝ)
    (h : ∀ a, wnorm (y a) (fun i => w ⟨a, i⟩) = wnorm (e a) fun i => s ⟨a, i⟩) :
    wnorm (hV.collectedBasis y) w = wnorm (hV.collectedBasis e) s := by
  have one (y e : ∀ a, Basis (Fin (κ a)) K (V a)) (w s : (Σ a, Fin (κ a)) → ℝ)
      (h : ∀ a, wnorm (y a) (fun i => w ⟨a, i⟩) = wnorm (e a) fun i => s ⟨a, i⟩) (v : W) :
      wnorm (hV.collectedBasis y) w v ≤ wnorm (hV.collectedBasis e) s v := by
    conv_lhs => rw [← (hV.collectedBasis e).sum_repr v]
    refine wnorm_sum_le _ w _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
    have q : wnorm (hV.collectedBasis y) w (hV.collectedBasis e i) = Real.exp (s i) := by
      rw [hV.collectedBasis_coe]
      change wnorm (hV.collectedBasis y) w ((e i.1 i.2 : V i.1) : W) = _
      rw [coll_restrict, h, wnorm_basis]
    rw [wnorm_smul, q]
    exact coord_le _ s v i
  exact funext fun v => le_antisymm (one y e w s h v) (one e y s w (fun a => (h a).symm) v)

/-- Two split norms have a common adapted basis. -/
theorem along_common {x x' : Bld K W n} (h : Along hV κ x) (h' : Along hV κ x') :
    ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w w' : (Σ a, Fin (κ a)) → ℝ),
      x.val = wnorm (hV.collectedBasis y) w ∧ x'.val = wnorm (hV.collectedBasis y) w' := by
  obtain ⟨y₁, w₁, h₁⟩ := h
  obtain ⟨y₂, w₂, h₂⟩ := h'
  choose y w w' h h' using fun a => common (y₁ a) (y₂ a) (fun i => w₁ ⟨a, i⟩) fun i => w₂ ⟨a, i⟩
  exact ⟨y, fun i => w i.1 i.2, fun i => w' i.1 i.2, h₁.trans (coll_congr hV _ _ _ _ h),
    h₂.trans (coll_congr hV _ _ _ _ h')⟩

/-- The distance is at least the distance of the volumes of the blocks. -/
theorem vol_low (β : ∀ a, Basis (Fin (κ a)) K (V a)) {x x' : Bld K W n} (h : Along hV κ x) (h' : Along hV κ x') :
    ∑ a, (κ a : ℝ)⁻¹*(bvol β x.val a-bvol β x'.val a)^2 ≤ dist x x'^2 := by
  obtain ⟨y, w, w', h, h'⟩ := along_common hV h h'
  rw [dist_index _ h h', Fintype.sum_sigma, h, h']
  refine sum_le_sum fun a _ => ?_
  rw [vol_blocks, vol_blocks, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  rcases (Nat.zero_le (κ a)).eq_or_lt with z | p
  · rw [show (κ a : ℝ)⁻¹ = 0 by rw [← z, Nat.cast_zero, inv_zero], zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have p : (0 : ℝ) < κ a := Nat.cast_pos.mpr p
  rw [inv_mul_le_iff₀ p]
  have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun i : Fin (κ a) => w ⟨a, i⟩-w' ⟨a, i⟩)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  refine this.trans_eq ?_
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The local form of a map at a point: it is split near the point, and the
distances are those of the volumes of the blocks up to small errors. -/
def LocalForm (v : E → Bld K W n) (x₀ : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ)
    (β : ∀ a, Basis (Fin (κ a)) K (V a)), (∃ R > 0, ∀ x ∈ ball x₀ R, Along hV κ (v x)) ∧
      ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball x₀ r, ∀ x' ∈ ball x₀ r,
        dist (v x) (v x')^2 ≤ ∑ a, (κ a : ℝ)⁻¹*(bvol β (v x).val a-bvol β (v x').val a)^2+(ε*‖x-x'‖)^2

/-- The Lipschitz constant is attained by a segment at a point with a local form. -/
theorem exact_split [ProperSpace K] {v : E → Bld K W n} {Λ : ℝ} (Λ0 : 0 < Λ) (lip : ∀ x y, dist (v x) (v y) ≤ Λ*‖x-y‖)
    (sub : ∀ F : Bld K W n → ℝ, ConvFun F → (∃ B : ℝ, ∀ x y, |F x-F y| ≤ B*dist x y) → WSub μ o Set.univ fun x => F (v x))
    {β₀ : Basis (Fin n) K W} {c₀ : ℝ} (unit : ∀ x, lvol β₀ (v x).val = c₀) {y : E} (form : LocalForm v y)
    (at₀ : ∀ r > 0, ∀ ε > 0, ∃ z h, ‖z-y‖ < r ∧ h ≠ 0 ∧ ‖h‖ < r ∧ (Λ-ε)*‖h‖ ≤ dist (v z) (v (z+h))) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ r > 0, ∀ s ∈ Set.Icc 0 r, dist (v y) (v (y+s • e)) = Λ*s := by
  obtain ⟨ι, _, _, V, hV, κ, β, ⟨R, R0, along⟩, form⟩ := form
  let S (a : ι) (x : E) : ℝ := bvol β (v x).val a
  have cv : Continuous v := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0.le⟩) fun x y => by
    rw [dist_eq_norm]; exact lip x y).continuous
  have cS (a) : Continuous (S a) := (Bld.vol_cont (β a)).comp cv
  have subS (a) : WSub μ o (ball y R) (S a) :=
    (sub _ (Bld.vol_conv (β a)) ⟨κ a, Bld.vol_lip (β a)⟩).mono μ o (Set.subset_univ _)
  obtain ⟨C, hC⟩ := lvol_change β₀ (hV.collectedBasis β)
  have neg (a) : WSub μ o (ball y R) fun x => -S a x := by
    refine (WSub.sum μ o (univ.erase a) cS subS (-(c₀+C))).congr μ o fun x hx => ?_
    have t := add_sum_erase univ (fun c => S c x) (mem_univ a)
    have q : ∑ c, S c x = c₀+C := by
      rw [← unit x, ← hC]
      obtain ⟨y, w, h⟩ := along x hx
      simp only [S]
      rw [h]
      exact vol_total hV β y w
    rw [q] at t
    linarith
  let T (x : E) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => (Real.sqrt (κ a))⁻¹*S a x
  have nT (x x' : E) : ‖T x-T x'‖^2 = ∑ a, (κ a : ℝ)⁻¹*(S a x-S a x')^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun a _ => ?_
    simp only [T, PiLp.sub_apply]
    rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have lipS (a) (x x' : E) : |S a x-S a x'| ≤ κ a*Λ*‖x-x'‖ := by
    refine (Bld.vol_lip (β a) (v x) (v x')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip x x') (Nat.cast_nonneg _)
  refine exact_dir μ o (T := T) (D := fun x x' => dist (v x) (v x')) (A := Real.sqrt (∑ a, (κ a : ℝ)⁻¹*(κ a*Λ)^2))
    (Real.sqrt_nonneg _) (fun x x' => ?_) Λ0 R0 (fun x hx x' hx' => ?_) lip (fun q => ?_) (fun ε ε0 => ?_) at₀
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [nT, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity), sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (sq_le_sq' ?_ (abs_le.mp (lipS a x x')).2) (by positivity)
    linarith [(abs_le.mp (lipS a x x')).1]
  · refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [nT]
    exact vol_low hV β (along x hx) (along x' hx')
  · have := WSub.comb μ o cS subS neg fun a => q a*(Real.sqrt (κ a))⁻¹
    have e : (fun x => ⟪q, T x⟫) = fun x => ∑ a, q a*(Real.sqrt (κ a))⁻¹*S a x := by
      funext x
      rw [PiLp.inner_apply]
      refine sum_congr rfl fun a _ => ?_
      simp only [T, RCLike.inner_apply, conj_trivial]
      ring
    rwa [e]
  · obtain ⟨r, r0, h⟩ := form ε ε0
    refine ⟨r, r0, fun x hx x' hx' => ?_⟩
    rw [nT]
    exact h x hx x' hx'

/-- The map is split by one direct sum with at least two summands, sends the lines in the direction `e` to
geodesics of speed `Λ`, and has affine volumes of the blocks. -/
def Lined (v : E → Bld K W n) (Λ : ℝ) (e : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ)
    (β : ∀ a, Basis (Fin (κ a)) K (V a)) (z : ι → ℝ) (ℓ : ι → E →L[ℝ] ℝ), Function.Injective z ∧
      Nontrivial ι ∧ (∀ a, 0 < κ a) ∧ Real.sqrt (speed κ z) = Λ ∧ (∀ x, Along hV κ (v x)) ∧
        (∀ a x, bvol β (v x).val a = bvol β (v 0).val a+ℓ a x) ∧ (∀ a, ℓ a e = κ a*z a) ∧ ∀ x, ∑ a, ℓ a x = 0

/-- A harmonic map on a flat space whose Lipschitz constant is almost attained near one point is
split, if it has a local form at some point. -/
theorem tangent [Finite K] [ProperSpace K] {v : E → Bld K W n} {Λ : ℝ} (Λ0 : 0 < Λ)
    (lip : ∀ x y, dist (v x) (v y) ≤ Λ*‖x-y‖)
    (sub : ∀ F : Bld K W n → ℝ, ConvFun F → (∃ B : ℝ, ∀ x y, |F x-F y| ≤ B*dist x y) → WSub μ o Set.univ fun x => F (v x))
    (vis : ∀ y y', Vis (fun k => pr (o k) (o k)) (fun z => dist (v (one E z)) (v (two E z))) (pr y y'))
    {β₀ : Basis (Fin n) K W} {c₀ : ℝ} (unit : ∀ x, lvol β₀ (v x).val = c₀) {x₀ y : E} (form : LocalForm v y)
    (at₀ : ∀ r > 0, ∀ ε > 0, ∃ z h, ‖z-x₀‖ < r ∧ h ≠ 0 ∧ ‖h‖ < r ∧ (Λ-ε)*‖h‖ ≤ dist (v z) (v (z+h))) :
    ∃ e : E, ‖e‖ = 1 ∧ (∀ y s t, dist (v (y+s • e)) (v (y+t • e)) = Λ*|t-s|) ∧ Lined v Λ e := by
  have cv : Continuous v := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0.le⟩) fun x y => by
    rw [dist_eq_norm]; exact lip x y).continuous
  have at₁ := spread o (D := fun x x' => dist (v x) (v x')) Λ0.le
    ((cv.comp (one E).continuous).dist (cv.comp (two E).continuous)) (fun _ _ => dist_nonneg) lip (fun y y' y'' => by
      have := dist_triangle (v y) (v y'') (v y')
      have l := lip y'' y'
      rw [norm_sub_rev] at l
      linarith) vis at₀ y
  obtain ⟨e, ne, r, r0, h⟩ := exact_split μ o Λ0 lip sub unit form at₁
  have line := flat_lines o Λ0.le lip vis ne r0 h
  exact ⟨e, ne, line, flat_core μ o Λ0 lip sub unit line⟩
end Split

end HarmonicMaps
