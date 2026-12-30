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

public import LeanK6.SphereIntegrality.HarmonicMaps.Lines
public import LeanK6.SphereIntegrality.HarmonicMaps.Volume
public import LeanK6.SphereIntegrality.HarmonicMaps.Smooth
public import LeanK6.SphereIntegrality.HarmonicMaps.Splitting
public import LeanK6.SphereIntegrality.HarmonicMaps.Geodesic
public import LeanK6.SphereIntegrality.HarmonicMaps.Couple

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Harmonic maps with a line

A Lipschitz harmonic map from a flat space to the norms over a finite field,
which sends every line in one direction to a geodesic, is split by one direct
sum, and the volumes of the blocks are affine (`flat_core`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum MeasureTheory

section Blocks
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}

/-- The subspaces of equal slope form a direct sum. -/
theorem slopes_internal (b : Basis (Fin n) K W) {t : Fin n → ℝ} {z : ι → ℝ} (hz : Function.Injective z)
    (ht : ∀ i, ∃ a, t i = z a) : IsInternal fun a => Submodule.span K (b '' {i | t i = z a}) := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.mpr fun a => ?_
    have : ⨆ c, ⨆ (_ : c ≠ a), Submodule.span K (b '' {i | t i = z c}) ≤ Submodule.span K (b '' {i | t i ≠ z a}) := by
      refine iSup₂_le fun c hc => Submodule.span_mono (Set.image_mono fun i hi => ?_)
      have hi : t i = z c := hi
      change t i ≠ z a
      rw [hi]; exact hz.ne hc
    refine (b.linearIndependent.disjoint_span_image ?_).mono_right this
    exact Set.disjoint_left.mpr fun i hi hi' => hi' hi
  · refine eq_top_iff.mpr (b.span_eq.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := ht i
    exact Submodule.mem_iSup_of_mem a (Submodule.subset_span ⟨i, ha, rfl⟩)

/-- The part of a basis in a subspace of equal slope. -/
theorem part (b : Basis (Fin n) K W) (S : Set (Fin n)) {F : Submodule K W} (hF : F = Submodule.span K (b '' S)) {k : ℕ}
    (β : Basis (Fin k) K F) : ∃ (e : Fin k ≃ S) (y : Basis (Fin k) K F), ∀ i, (y i : W) = b (e i) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have li : LinearIndependent K fun i : S => b i := b.linearIndependent.comp _ Subtype.val_injective
  have r : Set.range (fun i : S => b i) = b '' S := by
    rw [Set.image_eq_range]
  have c := finrank_span_eq_card li
  rw [r, ← hF, finrank_eq_card_basis β, Fintype.card_fin] at c
  let e : Fin k ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, c])
  let y₀ (i : Fin k) : F := ⟨b (e i), hF ▸ Submodule.subset_span ⟨e i, (e i).2, rfl⟩⟩
  have ly : LinearIndependent K y₀ := LinearIndependent.of_comp F.subtype (li.comp e e.injective)
  have : FiniteDimensional K F := β.finiteDimensional_of_finite
  refine ⟨e, basisOfLinearIndependentOfCardEqFinrank' y₀ ly (by rw [finrank_eq_card_basis β]), fun i => ?_⟩
  simp [y₀, basisOfLinearIndependentOfCardEqFinrank']

/-- A basis adapted to a direct sum is a collected basis. -/
theorem collect (β : ∀ a, Basis (Fin (κ a)) K (V a)) (b : Basis (Fin n) K W) {t : Fin n → ℝ} {z : ι → ℝ}
    (hz : Function.Injective z) (ht : ∀ i, ∃ a, t i = z a) (h : ∀ a, V a = Submodule.span K (b '' {i | t i = z a})) :
    ∃ (σ : (Σ a, Fin (κ a)) ≃ Fin n) (y : ∀ a, Basis (Fin (κ a)) K (V a)), (∀ i, t (σ i) = z i.1) ∧
      ∀ u, wnorm b u = wnorm (hV.collectedBasis y) (u ∘ σ) := by
  choose e y hy using fun a => part b _ (h a) (β a)
  let f (i : Σ a, Fin (κ a)) : Fin n := e i.1 i.2
  have hf (i) : t (f i) = z i.1 := (e i.1 i.2).2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a, i⟩ ⟨a', i'⟩ q
      have : a = a' := hz (by rw [← hf ⟨a, i⟩, ← hf ⟨a', i'⟩, q])
      subst this
      have : i = i' := (e a).injective (Subtype.ext q)
      rw [this]
    · intro i
      obtain ⟨a, ha⟩ := ht i
      exact ⟨⟨a, (e a).symm ⟨i, ha⟩⟩, by simp [f]⟩
  let σ := Equiv.ofBijective f bij
  refine ⟨σ, y, hf, fun u => ?_⟩
  have q : hV.collectedBasis y = b.reindex σ.symm := by
    ext i
    rw [hV.collectedBasis_coe, Basis.reindex_apply]
    exact hy i.1 i.2
  rw [q]
  funext v
  simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply, Equiv.symm_symm]
  exact (σ.iSup_comp (g := fun i => ‖b.repr v i‖*Real.exp (u i))).symm

/-- The restriction of a split norm to a block. -/
theorem coll_restrict (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ) (a : ι) (v : V a) :
    wnorm (hV.collectedBasis y) w v = wnorm (y a) (fun i => w ⟨a, i⟩) v := by
  revert v
  refine congrFun (f := fun v : V a => wnorm (hV.collectedBasis y) w v) ?_
  refine wnorm_eq_of (y a) _ fun c => ?_
  have e : ((∑ i, c i • y a i : V a) : W) = ∑ i, c i • hV.collectedBasis y ⟨a, i⟩ := by
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hV.collectedBasis_coe]
  rw [e]
  refine le_antisymm (wnorm_sum_le _ w _ _ (Real.iSup_nonneg fun _ => by positivity) fun i _ => ?_)
    (Real.iSup_le (fun i => ?_) (wnorm_nonneg _ _ _))
  · rw [wnorm_smul, wnorm_basis]
    exact le_ciSup (f := fun i => ‖c i‖*Real.exp (w ⟨a, i⟩)) (Set.finite_range _).bddAbove i
  · have q : (hV.collectedBasis y).repr (∑ i, c i • hV.collectedBasis y ⟨a, i⟩) ⟨a, i⟩ = c i := by
      have r (l : Fin (κ a)) : (hV.collectedBasis y).repr (c l • hV.collectedBasis y ⟨a, l⟩) ⟨a, i⟩ =
          if l = i then c l else 0 := by
        rw [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, eq_comm]
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      simp only [r, sum_ite_eq', mem_univ, ite_true]
    have := coord_le (hV.collectedBasis y) w (∑ i, c i • hV.collectedBasis y ⟨a, i⟩) ⟨a, i⟩
    rwa [q] at this

/-- The volumes of the blocks of a split norm. -/
theorem vol_blocks (β y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ) (a : ι) :
    bvol β (wnorm (hV.collectedBasis y) w) a = ∑ i, w ⟨a, i⟩-Real.log ‖(β a).det (y a)‖ := by
  rw [bvol, show (fun v : V a => wnorm (hV.collectedBasis y) w v) = wnorm (y a) (fun i => w ⟨a, i⟩) from
    funext (coll_restrict hV y w a), lvol_eq]

theorem vol_total (β y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ) :
    ∑ a, bvol β (wnorm (hV.collectedBasis y) w) a = lvol (hV.collectedBasis β) (wnorm (hV.collectedBasis y) w) := by
  simp only [vol_blocks, lvol_eq, det_blocks, norm_prod, sum_sub_distrib, Fintype.sum_sigma]
  rw [Real.log_prod fun a _ => norm_ne_zero_iff.mpr (det_ne _ _)]
end Blocks

section Sums
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped ContDiff

theorem WSub.sum {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {U : Set E} (cf : ∀ a, Continuous (f a))
    (h : ∀ a, WSub μ b U (f a)) (c : ℝ) : WSub μ b U fun x => ∑ a ∈ S, f a x+c := fun ψ s k t p => by
  have ch : Continuous fun z => ∑ l, hess ψ z (b l) (b l) := by
    have h := (s.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    exact continuous_finsetSum _ fun l _ => (h.clm_apply continuous_const).clm_apply continuous_const
  have kh : HasCompactSupport fun z => ∑ l, hess ψ z (b l) (b l) :=
    ((k.fderiv ℝ).fderiv ℝ).comp_left (g := fun l : E →L[ℝ] E →L[ℝ] ℝ => ∑ i, l (b i) (b i)) (by simp)
  have i {g : E → ℝ} (cg : Continuous g) : Integrable (fun z => g z*∑ l, hess ψ z (b l) (b l)) μ :=
    (cg.mul ch).integrable_of_hasCompactSupport kh.mul_left
  have h₁ (a) : 0 ≤ ∫ z, f a z*∑ l, hess ψ z (b l) (b l) ∂μ := by
    have := h a ψ s k t p
    simpa only [one_id, mul_one] using this
  have h₂ : 0 ≤ ∫ z, c*∑ l, hess ψ z (b l) (b l) ∂μ := by
    have := flat_const μ b U c ψ s k t p
    simpa only [one_id, mul_one] using this
  simp only [one_id, mul_one, add_mul, sum_mul]
  rw [integral_add (integrable_finsetSum _ fun a _ => i (cf a)) (i continuous_const),
    integral_finsetSum _ fun a _ => i (cf a)]
  exact add_nonneg (sum_nonneg fun a _ => h₁ a) h₂
end Sums

section Lines
variable {Y : Type*} [MetricSpace Y] [Hadamard Y] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {η : Type*} [Fintype η] (o : OrthonormalBasis η ℝ E)

/-- One short segment of the largest speed gives geodesic lines through every point. -/
theorem flat_lines {v : E → Y} {Λ : ℝ} (Λ0 : 0 ≤ Λ) (lip : ∀ x y, dist (v x) (v y) ≤ Λ*‖x-y‖)
    (vis : ∀ y y', Vis (fun k => pr (o k) (o k)) (fun z => dist (v (one E z)) (v (two E z))) (pr y y')) {e : E}
    (ne : ‖e‖ = 1) {r : ℝ} (r0 : 0 < r) {y₀ : E} (h : ∀ s ∈ Set.Icc 0 r, dist (v y₀) (v (y₀+s • e)) = Λ*s) (y : E) (s t : ℝ) :
    dist (v (y+s • e)) (v (y+t • e)) = Λ*|t-s| := by
  have cv : Continuous v := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0⟩) fun x y => by
    rw [dist_eq_norm]; exact lip x y).continuous
  refine global_line (g := fun s => v (y+s • e)) r0 (fun s t ht => ?_) s t
  have n : ‖t • e‖ = t := by rw [norm_smul, ne, mul_one, Real.norm_of_nonneg ht.1]
  have := attained o (D := fun x x' => dist (v x) (v x')) Λ0
    ((cv.comp (one E).continuous).dist (cv.comp (two E).continuous)) lip (fun y y' y'' => by
      have := dist_triangle_right (v y') (v y) (v y'')
      have := dist_triangle (v y) (v y'') (v y')
      have l := lip y'' y'
      rw [norm_sub_rev] at l
      linarith) vis (x₀ := y₀) (h := t • e) (by rw [n]; exact h t ht) (y+s • e)
  rw [n, add_assoc, ← add_smul] at this
  exact this
end Lines

section Core
variable {K : Type} [NormedField K] [IsUltrametricDist K] [Finite K] [ProperSpace K] {W : Type} [AddCommGroup W]
  [Module K W] {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] {η : Type} [Fintype η]
  (o : OrthonormalBasis η ℝ E)

/-- A harmonic map with parallel geodesic lines is split, with affine volumes. -/
theorem flat_core {v : E → Bld K W n} {Λ : ℝ} (Λ0 : 0 < Λ) (lip : ∀ x y, dist (v x) (v y) ≤ Λ*‖x-y‖)
    (sub : ∀ F : Bld K W n → ℝ, ConvFun F → (∃ B : ℝ, ∀ x y, |F x-F y| ≤ B*dist x y) → WSub μ o Set.univ fun x => F (v x))
    {β₀ : Basis (Fin n) K W} {c₀ : ℝ} (unit : ∀ x, lvol β₀ (v x).val = c₀) {e : E}
    (line : ∀ y s t, dist (v (y+s • e)) (v (y+t • e)) = Λ*|t-s|) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ)
      (β : ∀ a, Basis (Fin (κ a)) K (V a)) (z : ι → ℝ) (ℓ : ι → E →L[ℝ] ℝ), Function.Injective z ∧
        Nontrivial ι ∧ (∀ a, 0 < κ a) ∧ Real.sqrt (speed κ z) = Λ ∧ (∀ x, ∃ (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ),
          (v x).val = wnorm (hV.collectedBasis y) w) ∧ (∀ a x, bvol β (v x).val a = bvol β (v 0).val a+ℓ a x) ∧
            (∀ a, ℓ a e = κ a*z a) ∧ ∀ x, ∑ a, ℓ a x = 0 := by
  classical
  -- every line lies in an apartment, and the slopes give one direct sum
  choose b u t hb using fun y => Bld.frame_line (K := K) (γ := fun s => v (y+s • e)) (c := Λ) (line y)
  let ι : Type := {a // a ∈ univ.image (t 0)}
  let _ : Fintype ι := (inferInstance : Fintype {a // a ∈ univ.image (t 0)})
  let z (a : ι) : ℝ := a.1
  have hz : Function.Injective z := Subtype.val_injective
  let V (a : ι) : Submodule K W := Submodule.span K (b 0 '' {i | t 0 i = z a})
  have ht₀ (i) : ∃ a, t 0 i = z a := ⟨⟨t 0 i, mem_image_of_mem _ (mem_univ i)⟩, rfl⟩
  have hV : IsInternal V := slopes_internal (b 0) hz ht₀
  have par (y : E) (a : ℝ) : Submodule.span K (b 0 '' {i | t 0 i = a}) = Submodule.span K (b y '' {i | t y i = a}) := by
    refine Bld.parallel (u := u 0) (u' := u y) (D := Λ*‖y‖) (fun s => ?_) a
    rw [← hb, ← hb]
    refine (lip _ _).trans_eq ?_
    rw [add_sub_add_right_eq_sub, zero_sub, norm_neg]
  have ht (y : E) (i) : ∃ a, t y i = z a := by
    by_contra! no
    have mem : b y i ∈ Submodule.span K (b y '' {j | t y j = t y i}) := Submodule.subset_span ⟨i, rfl, rfl⟩
    rw [← par] at mem
    have : {j | t 0 j = t y i} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj => by
      obtain ⟨a, ha⟩ := ht₀ j
      exact no a (hj.symm.trans ha)
    rw [this, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at mem
    exact (b y).ne_zero i mem
  have fd : FiniteDimensional K W := (b 0).finiteDimensional_of_finite
  let κ (a : ι) : ℕ := finrank K (V a)
  let β (a : ι) : Basis (Fin (κ a)) K (V a) := finBasis K (V a)
  choose σ y hσ hy using fun x => collect hV β (b x) hz (ht x) fun a => par x (z a)
  have at₀ (x : E) (s : ℝ) : (v (x+s • e)).val = wnorm (hV.collectedBasis (y x)) fun i => (u x) (σ x i)+s*z i.1 := by
    have h : (v (x+s • e)).val = wnorm (b x) fun i => u x i+s*t x i := congrArg Subtype.val (hb x s)
    rw [h, hy]
    congr 1; funext i
    simp only [Function.comp_apply, hσ]
  have split (x : E) : (v x).val = wnorm (hV.collectedBasis (y x)) fun i => (u x) (σ x i) := by
    have := at₀ x 0
    simpa only [zero_smul, add_zero, zero_mul] using this
  let S (a : ι) (x : E) : ℝ := bvol β (v x).val a
  have cv : Continuous v := (LipschitzWith.of_dist_le_mul (K := ⟨Λ, Λ0.le⟩) fun x y => by
    rw [dist_eq_norm]; exact lip x y).continuous
  have eS (a) : S a = fun x => Bld.vol (β a) (v x) := rfl
  have cS (a) : Continuous (S a) := (Bld.vol_cont (β a)).comp cv
  have subS (a) : WSub μ o Set.univ (S a) := sub _ (Bld.vol_conv (β a)) ⟨κ a, Bld.vol_lip (β a)⟩
  -- the total volume is constant
  have total : ∃ C, ∀ x, ∑ a, S a x = C := by
    refine ⟨c₀+(-Real.log ‖(hV.collectedBasis β).det (β₀.reindex (σ 0).symm)‖), fun x => ?_⟩
    have r : (v x).val = wnorm (b x) (u x) := by
      have := hb x 0
      simp only [zero_smul, add_zero, zero_mul] at this
      exact congrArg Subtype.val this
    have h₁ : ∑ a, S a x = lvol (hV.collectedBasis β) (v x).val := by
      simp only [S]
      rw [split x]
      exact vol_total hV β (y x) _
    have r' : wnorm (b x) (u x) = wnorm ((b x).reindex (σ 0).symm) (u x ∘ σ 0) := by
      funext w
      simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply, Equiv.symm_symm]
      exact ((σ 0).iSup_comp (g := fun i => ‖(b x).repr w i‖*Real.exp (u x i))).symm
    have h₂ := unit x
    rw [r, lvol_eq] at h₂
    have d : β₀.det (b x) = (β₀.reindex (σ 0).symm).det ((b x).reindex (σ 0).symm) := by
      rw [Basis.det_reindex]
      congr 1
      funext i; simp
    rw [h₁, r, r', lvol_eq, det_chain _ (β₀.reindex (σ 0).symm), norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (det_ne _ _)) (norm_ne_zero_iff.mpr (det_ne _ _)), ← d, ← h₂]
    have := (σ 0).sum_comp (u x)
    simp only [Function.comp_apply, this]
    ring
  obtain ⟨C, hC⟩ := total
  have neg (a) : WSub μ o Set.univ fun x => -S a x := by
    have h := WSub.sum μ o (univ.erase a) cS subS (-C)
    have q : (fun x => ∑ c ∈ univ.erase a, S c x+-C) = fun x => -S a x := by
      funext x
      have := add_sum_erase univ (fun c => S c x) (mem_univ a)
      rw [hC] at this
      linarith
    rwa [q] at h
  have lipS (a) (x x' : E) : |S a x-S a x'| ≤ κ a*Λ*‖x-x'‖ := by
    refine (Bld.vol_lip (β a) (v x) (v x')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip x x') (Nat.cast_nonneg _)
  choose ℓ hℓ using fun a => liouville μ o (by positivity : 0 ≤ κ a*Λ) (lipS a) (subS a) (neg a)
  have slope (a) : ℓ a e = κ a*z a := by
    have h₁ := hℓ a (0+(1 : ℝ) • e)
    rw [zero_add, one_smul] at h₁
    have h₂ : S a (0+(1 : ℝ) • e) = S a 0+κ a*z a := by
      simp only [S]
      rw [at₀ 0 1, split 0, vol_blocks, vol_blocks, sum_add_distrib]
      simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [zero_add, one_smul] at h₂
    linarith
  have sumℓ (x) : ∑ a, ℓ a x = 0 := by
    have h₁ := hC x
    rw [← hC 0] at h₁
    simp only [hℓ _ x, sum_add_distrib] at h₁
    linarith
  have sp : Real.sqrt (speed κ z) = Λ := by
    have h := line 0 0 1
    rw [hb, hb, Bld.dist_pt, sub_zero, abs_one, mul_one] at h
    rw [← h]
    congr 1
    rw [speed, ← (σ 0).sum_comp]
    exact sum_congr rfl fun i _ => by rw [hσ]; ring
  have pos (a : ι) : 0 < κ a := by
    obtain ⟨i, -, hi⟩ := mem_image.mp a.2
    have mem : b 0 i ∈ V a := Submodule.subset_span ⟨i, hi, rfl⟩
    have : Nontrivial (V a) := ⟨⟨⟨b 0 i, mem⟩, 0, fun h => (b 0).ne_zero i (congrArg Subtype.val h)⟩⟩
    exact finrank_pos
  refine ⟨ι, inferInstance, inferInstance, V, hV, κ, β, z, ℓ, hz, ?_, pos, sp, fun x => ⟨y x, _, split x⟩, hℓ, slope, sumℓ⟩
  -- one block would have slope zero
  by_contra no
  rw [not_nontrivial_iff_subsingleton] at no
  have z0 (a : ι) : z a = 0 := by
    have h := sumℓ e
    rw [Fintype.sum_subsingleton _ a, slope] at h
    exact (mul_eq_zero.mp h).resolve_left (by have := pos a; positivity)
  have : speed κ z = 0 := by simp [speed, z0]
  rw [this, Real.sqrt_zero] at sp
  exact Λ0.ne sp
end Core
end HarmonicMaps
