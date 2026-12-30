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

public import LeanK6.SphereIntegrality.HarmonicMaps.Sheet
public import LeanK6.SphereIntegrality.HarmonicMaps.Reduce
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # One basis at a stable point

Where the weights near a point are those at the point, the parts of the blocks
with volume zero have metric derivative zero, so they are constant. The map is
then given in one basis by the volumes of the blocks. -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set Module Finset DirectSum Asymptotics
open scoped ContDiff

section Little
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map with metric derivative zero on a ball is constant. -/
theorem const_little {Y : Type} [PseudoMetricSpace Y] {φ : E → Y} {y : E} {r : ℝ}
    (h : ∀ x ∈ ball y r, ∀ ε > 0, ∀ᶠ z in 𝓝 x, dist (φ z) (φ x) ≤ ε*‖z-x‖) : ∀ x ∈ ball y r, dist (φ x) (φ y) = 0 := by
  intro x hx
  have r0 : 0 < r := dist_nonneg.trans_lt hx
  have d : ∀ x ∈ ball y r, HasFDerivWithinAt (fun z => dist (φ z) (φ y)) (0 : E →L[ℝ] ℝ) (ball y r) x := fun x hx => by
    refine HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr fun ε ε0 => ?_))
    filter_upwards [h x hx ε ε0] with z hz
    rw [_root_.zero_apply, sub_zero, Real.norm_eq_abs]
    exact (abs_dist_sub_le _ _ _).trans hz
  have := (convex_ball y r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) d (fun x _ => by simp) (mem_ball_self r0) hx
  exact le_antisymm (by simpa using this) dist_nonneg

/-- The square of the increment of a differentiable function. -/
theorem sq_little {S : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : HasFDerivAt S L x) :
    (fun z => (S z-S x)^2-(L (z-x))^2) =o[𝓝 x] fun z => ‖z-x‖^2 := by
  have a := hasFDerivAt_iff_isLittleO.mp h
  have b : (fun z => S z-S x+L (z-x)) =O[𝓝 x] fun z => z-x := h.isBigO_sub.add (L.isBigO_sub _ _)
  have := a.norm_right.mul_isBigO b.norm_right
  refine this.congr (fun z => by ring) fun z => by ring
end Little

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}
  {u : E → Bld K W n} {y : E}

/-- When the weights at nearby points are among given functions, the weights of a
form follow them. -/
theorem Form.follow (F : Form u y) {k : ℕ} {w : Fin k → E → E →L[ℝ] ℝ} (cw : ∀ l, ContinuousAt (w l) y)
    (inj : Function.Injective fun l => w l y) {f : F.ι → Fin k} (same : ∀ a, F.κ a ≠ 0 → F.wt a y = w (f a) y)
    (st : ∀ᶠ x in 𝓝 y, ∃ G : Form u x, ∀ b, G.κ b ≠ 0 → ∃ l, G.wt b x = w l x) :
    ∀ᶠ x in 𝓝 y, ∃ (G : Form u x) (π : (Σ a, Fin (G.κ a)) ≃ Σ a, Fin (F.κ a)),
      (∀ i, G.wt i.1 x = w (f (π i).1) x) ∧ ∀ a, fderiv ℝ (F.S a) x = (F.κ a : ℝ) • w (f a) x := by
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ > 0, ∀ l l', l ≠ l' → γ ≤ ‖w l y-w l' y‖ := by
    have : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ l l', l ≠ l' → γ ≤ ‖w l y-w l' y‖ := by
      refine eventually_all.mpr fun l => eventually_all.mpr fun l' => ?_
      by_cases e : l = l'
      · exact Eventually.of_forall fun _ h => (h e).elim
      · have : 0 < ‖w l y-w l' y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun q => e (inj q))
        exact ((eventually_le_nhds this).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    obtain ⟨γ, h, h'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨γ, h', h⟩
  have c₁ : ∀ᶠ x in 𝓝 y, ∀ l, ‖w l x-w l y‖ < γ/5 := eventually_all.mpr fun l => by
    simpa only [dist_eq_norm] using Metric.continuousAt_iff'.mp (cw l) (γ/5) (by positivity)
  have c₂ : ∀ᶠ x in 𝓝 y, ∀ a, ‖F.wt a x-F.wt a y‖ < γ/5 := eventually_all.mpr fun a => by
    simpa only [dist_eq_norm] using Metric.continuousAt_iff'.mp (F.wt_cont a) (γ/5) (by positivity)
  filter_upwards [F.compare (ε := γ/5) (by positivity), st, c₁, c₂] with x hx ⟨G, sx⟩ h₁ h₂
  obtain ⟨π, p, q⟩ := hx G
  have key (i) : G.wt i.1 x = w (f (π i).1) x := by
    obtain ⟨l, hl⟩ := sx i.1 (fun h => (Fin.cast h i.2).elim0)
    rw [hl]
    by_contra ne
    have ne' : l ≠ f (π i).1 := fun e => ne (by rw [e])
    have g := hγ _ _ ne'
    have s := same (π i).1 fun h => (Fin.cast h (π i).2).elim0
    have q' := q i
    rw [hl] at q'
    have e : w l y-w (f (π i).1) y = -(w l x-w l y)+(w l x-F.wt (π i).1 x)+(F.wt (π i).1 x-F.wt (π i).1 y) := by
      rw [s]; abel
    have t := norm_add₃_le (a := -(w l x-w l y)) (b := w l x-F.wt (π i).1 x) (c := F.wt (π i).1 x-F.wt (π i).1 y)
    rw [← e, norm_neg] at t
    linarith [h₁ l, h₂ (π i).1]
  refine ⟨G, π, key, fun a => ?_⟩
  rw [← p a]
  simp only [key, Equiv.apply_symm_apply, sum_const, card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

/-- The parts of volume zero have metric derivative zero. -/
theorem Form.still (F : Form u y) {k : ℕ} {w : Fin k → E → E →L[ℝ] ℝ} (cw : ∀ l, ContinuousAt (w l) y)
    (inj : Function.Injective fun l => w l y) {f : F.ι → Fin k} (same : ∀ a, F.κ a ≠ 0 → F.wt a y = w (f a) y)
    (st : ∀ᶠ x in 𝓝 y, ∃ G : Form u x, ∀ b, G.κ b ≠ 0 → ∃ l, G.wt b x = w l x) :
    ∀ᶠ x in 𝓝 y, ∀ a, ∀ ε > 0, ∀ᶠ z in 𝓝 x,
      dist (Bld.unit (F.β a) (Bld.res (F.β a) (u z))) (Bld.unit (F.β a) (Bld.res (F.β a) (u x))) ≤ ε*‖z-x‖ := by
  filter_upwards [F.follow cw inj same st, F.along.eventually_nhds, F.diff] with x ⟨G, π, p, q⟩ al dF a ε ε0
  have dG := G.diff.self_of_nhds
  -- the squares of the derivatives agree
  have sq (h : E) : ∑ b, (G.κ b : ℝ)⁻¹*(fderiv ℝ (G.S b) x h)^2 = ∑ a, (F.κ a : ℝ)⁻¹*(fderiv ℝ (F.S a) x h)^2 := by
    have l (b) : (G.κ b : ℝ)⁻¹*(fderiv ℝ (G.S b) x h)^2 = ∑ j : Fin (G.κ b), (w (f (π ⟨b, j⟩).1) x h)^2 := by
      have e (j : Fin (G.κ b)) : w (f (π ⟨b, j⟩).1) x h = (G.κ b : ℝ)⁻¹*fderiv ℝ (G.S b) x h := by rw [← p ⟨b, j⟩]; rfl
      simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (G.κ b) with z | n0
      · simp [z]
      · have : (G.κ b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0.ne'
        field_simp
    have r (a) : (F.κ a : ℝ)⁻¹*(fderiv ℝ (F.S a) x h)^2 = ∑ _j : Fin (F.κ a), (w (f a) x h)^2 := by
      rw [q a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, _root_.smul_apply, smul_eq_mul]
      rcases Nat.eq_zero_or_pos (F.κ a) with z | n0
      · simp [z]
      · have : (F.κ a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0.ne'
        field_simp
    simp only [l, r]
    rw [← Fintype.sum_sigma (fun i : Σ b, Fin (G.κ b) => (w (f (π i).1) x h)^2),
      ← Fintype.sum_sigma (fun i : Σ a, Fin (F.κ a) => (w (f i.1) x h)^2)]
    exact Equiv.sum_comp π fun i : Σ a, Fin (F.κ a) => (w (f i.1) x h)^2
  have o : (fun z => ∑ b, (G.κ b : ℝ)⁻¹*(G.S b z-G.S b x)^2-∑ a, (F.κ a : ℝ)⁻¹*(F.S a z-F.S a x)^2) =o[𝓝 x] fun z => ‖z-x‖^2 := by
    have o₁ := IsLittleO.sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) => (sq_little (dG b)).const_mul_left (G.κ b : ℝ)⁻¹
    have o₂ := IsLittleO.sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) => (sq_little (dF a)).const_mul_left (F.κ a : ℝ)⁻¹
    refine (o₁.sub o₂).congr_left fun z => ?_
    simp only [Finset.sum_apply, mul_sub, sum_sub_distrib]
    rw [sq (z-x)]; ring
  obtain ⟨r, r0, hr⟩ := G.near (ε/2) (by positivity)
  filter_upwards [o.def (c := ε^2/2) (by positivity), al, ball_mem_nhds x r0] with z hz az bz
  have n := hr z bz x (mem_ball_self r0)
  rw [dist_blocks F.hV F.β az al.self_of_nhds] at n
  have s (a) : dist (Bld.res (F.β a) (u z)) (Bld.res (F.β a) (u x))^2 =
      dist (Bld.unit (F.β a) (Bld.res (F.β a) (u z))) (Bld.unit (F.β a) (Bld.res (F.β a) (u x)))^2+
        (F.κ a : ℝ)⁻¹*(F.S a z-F.S a x)^2 := dist_unit _ _ _
  simp only [s, sum_add_distrib] at n
  have m := single_le_sum (f := fun a => dist (Bld.unit (F.β a) (Bld.res (F.β a) (u z))) (Bld.unit (F.β a) (Bld.res (F.β a) (u x)))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hz
  have hz' := (le_abs_self _).trans hz
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  change ∑ b, (G.κ b : ℝ)⁻¹*(G.S b z-G.S b x)^2-_ ≤ _ at hz'
  have n' : _ ≤ ∑ b, (G.κ b : ℝ)⁻¹*(G.S b z-G.S b x)^2+_ := n
  have : 0 ≤ ε^2*‖z-x‖^2 := by positivity
  nlinarith

/-- **One basis at a stable point.** -/
theorem Form.settle (F : Form u y) {k : ℕ} {w : Fin k → E → E →L[ℝ] ℝ} (cw : ∀ l, ContinuousAt (w l) y)
    (inj : Function.Injective fun l => w l y) {f : F.ι → Fin k} (same : ∀ a, F.κ a ≠ 0 → F.wt a y = w (f a) y)
    (st : ∀ᶠ x in 𝓝 y, ∃ G : Form u x, ∀ b, G.κ b ≠ 0 → ∃ l, G.wt b x = w l x) :
    (∀ a, ∀ᶠ x in 𝓝 y, fderiv ℝ (F.S a) x = (F.κ a : ℝ) • w (f a) x) ∧
      ∃ (b : Basis (Fin n) K W) (c : Fin n → F.ι) (s : Fin n → ℝ), ∀ᶠ x in 𝓝 y,
        (u x).val = wnorm b fun i => s i+(F.κ (c i) : ℝ)⁻¹*F.S (c i) x := by
  constructor
  · intro a
    filter_upwards [F.follow cw inj same st] with x hx
    obtain ⟨G, π, -, q⟩ := hx
    exact q a
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp (F.still cw inj same st)
  let v (a) (x : E) := Bld.unit (F.β a) (Bld.res (F.β a) (u x))
  have con (a) : ∀ x ∈ ball y r, v a x = v a y := fun x hx =>
    dist_eq_zero.mp (const_little (φ := v a) (fun x hx => hr x hx a) x hx)
  choose e s hs using fun a => Bld.exists_pt (v a y)
  obtain ⟨b₀, -⟩ := (u y).2
  let σ := (F.hV.collectedBasis e).indexEquiv b₀
  refine ⟨(F.hV.collectedBasis e).reindex σ, fun i => (σ.symm i).1, fun i => s (σ.symm i).1 (σ.symm i).2, ?_⟩
  filter_upwards [ball_mem_nhds y r0, F.along] with x hx ⟨β', w', h⟩
  have R (a) : Bld.res (F.β a) (u x) = Bld.pt (e a) fun i => s a i+(F.κ a : ℝ)⁻¹*F.S a x := by
    have c := con a x hx
    rw [hs a] at c
    have : Bld.res (F.β a) (u x) = Bld.shift (lvol (F.β a) (Bld.res (F.β a) (u x)).val/F.κ a) (v a x) := by
      obtain ⟨b', u', e'⟩ := Bld.exists_pt (Bld.res (F.β a) (u x))
      simp only [v, Bld.unit]
      rw [e', Bld.shift_pt, Bld.shift_pt]
      exact congrArg (Bld.pt b') (funext fun i => by ring)
    rw [this, c, Bld.shift_pt]
    refine congrArg (Bld.pt (e a)) (funext fun i => ?_)
    rw [div_eq_inv_mul]; rfl
  have full : (u x).val = wnorm (F.hV.collectedBasis e) fun i => s i.1 i.2+(F.κ i.1 : ℝ)⁻¹*F.S i.1 x := by
    rw [h]
    refine coll_congr F.hV _ _ _ _ fun a => ?_
    have := congrArg Subtype.val (R a)
    rw [res_along F.hV F.β β' w' h] at this
    exact this
  rw [full]
  funext v
  simp only [wnorm, Basis.repr_reindex_apply]
  exact (σ.symm.iSup_comp (g := fun i : Σ a, Fin (F.κ a) => ‖(F.hV.collectedBasis e).repr v i‖*
    Real.exp (s i.1 i.2+(F.κ i.1 : ℝ)⁻¹*F.S i.1 x))).symm
end HarmonicMaps
