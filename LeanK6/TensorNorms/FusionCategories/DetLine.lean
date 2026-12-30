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
public import LeanK6.TensorNorms.Filtrations.ValuedDet
public import LeanK6.TensorNorms.Filtrations.ProjectiveTensor
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section

namespace LeanK6.Flag.DetLine

open Module LeanK6.Orthogonal exteriorPower
open scoped TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

abbrev Frame (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Basis (Fin (finrank K V)) K V

abbrev Line (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  ↥(⋀[K]^(finrank K V) V)

omit [FiniteDimensional K V] in
def wedge (a : Frame K V) : Line K V := ιMulti K _ a

def coordinate (a : Frame K V) : Line K V ≃ₗ[K] K := by
  let f : Line K V →ₗ[K] K := alternatingMapLinearEquiv a.det
  have h : Function.Surjective f := by
    intro x
    refine ⟨x • wedge a, ?_⟩
    rw [map_smul]
    simp [f, wedge, Basis.det_self]
  have he : finrank K (Line K V) = finrank K K := by simp [Line]
  exact LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h, h⟩

theorem coordinate_wedge (a b : Frame K V) : coordinate a (wedge b) = a.det b :=
  alternatingMapLinearEquiv_apply_ιMulti a.det b

theorem wedge_ne (a : Frame K V) : wedge a ≠ 0 := by
  intro h
  have e := coordinate_wedge a a
  rw [h, map_zero, Basis.det_self] at e
  exact zero_ne_one e

theorem decompose (a : Frame K V) (x : Line K V) : coordinate a x • wedge a = x := by
  apply (coordinate a).injective
  rw [map_smul, coordinate_wedge, Basis.det_self, smul_eq_mul, mul_one]

theorem coordinate_change (a b : Frame K V) (x : Line K V) :
    coordinate a x = a.det b * coordinate b x := by
  conv_lhs => rw [← decompose b x]
  rw [map_smul, coordinate_wedge, smul_eq_mul, mul_comm]

variable {w : AddValuation K (WithTop ℝ)} {s t : V → WithTop ℝ} {q r : W → WithTop ℝ}

def norm (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) : Line K V → WithTop ℝ := by
  classical
  exact if h : ∃ a : Frame K V, IsONB w s a then w ∘ coordinate h.choose
    else w ∘ coordinate (finBasis K V)

theorem in_frame {a : Frame K V} (ha : IsONB w s a) (x : Line K V) :
    norm w s x = w (coordinate a x) := by
  have h : ∃ b : Frame K V, IsONB w s b := ⟨a,ha⟩
  rw [norm,dite_eq_left h,Function.comp_apply,coordinate_change _ a, w.map_mul,
    ← detChange_coe, onb_det_zero h.choose_spec ha, WithTop.coe_zero,zero_add]

theorem isNorm {a : Frame K V} (ha : IsONB w s a) : IsNorm w (norm w s) where
  top x := by
    rw [in_frame ha]
    by_cases h : x = 0
    · rw [h, map_zero, w.map_zero]; simp
    · exact iff_of_false (w.ne_top_iff.mpr ((map_ne_zero_iff _ (coordinate a).injective).mpr h)) h
  smul c x := by rw [in_frame ha, in_frame ha, map_smul, smul_eq_mul, w.map_mul]
  add x y := by rw [in_frame ha, in_frame ha, in_frame ha, map_add]; exact w.map_add _ _

theorem wedge_value {a : Frame K V} (ha : IsONB w s a) : norm w s (wedge a) = 0 := by
  rw [in_frame ha, coordinate_wedge, Basis.det_self, w.map_one]

theorem unique {a : Frame K V} (ha : IsONB w s a) {l : Line K V → WithTop ℝ}
    (hl : IsNorm w l) (hz : l (wedge a) = 0) : l = norm w s := by
  funext x
  rw [in_frame ha]
  conv_lhs => rw [← decompose a x, hl.smul, hz, add_zero]

theorem reference {a : Frame K V} (ha : IsONB w s a) :
    norm w s (wedge (finBasis K V)) = (volume w s : WithTop ℝ) := by
  rw [in_frame ha, coordinate_wedge, volume_onb ha, detChange_coe]

theorem difference {a b : Frame K V} (ha : IsONB w s a) (hb : IsONB w t b) (x : Line K V) :
    norm w s x = ((volume w s - volume w t : ℝ) : WithTop ℝ) + norm w t x := by
  rw [in_frame ha, in_frame hb, coordinate_change a b, w.map_mul, volume_diff ha hb, detChange_coe]

theorem difference_at {a b : Frame K V} (ha : IsONB w s a) (hb : IsONB w t b)
    (x : Line K V) (hx : x ≠ 0) :
    (norm w s x).untopD 0 - (norm w t x).untopD 0 = volume w s - volume w t := by
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (mt ((isNorm hb).top x).mp hx)
  rw [difference ha hb, ← hz, ← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe,
    add_sub_cancel_right]


section Exact
variable {p : V →ₗ[K] W} (hp : Function.Surjective p)

def indices (hp : Function.Surjective p) :
    Fin (finrank K (LinearMap.ker p)) ⊕ Fin (finrank K W) ≃ Fin (finrank K V) := by
  refine finSumFinEquiv.trans (finCongr ?_)
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, add_comm] at h
  exact h

variable {g g' : W →ₗ[K] V}

def combined (hp : Function.Surjective p)
    (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (hg : ∀ y, p (g y) = y) : Frame K V :=
  (splitBasis a b g hg).reindex (indices hp)

omit [FiniteDimensional K W] in
theorem combined_det (a a' : Frame K (LinearMap.ker p)) (b b' : Frame K W)
    (hg : ∀ y, p (g y) = y) (hg' : ∀ y, p (g' y) = y) :
    (combined hp a b hg).det (combined hp a' b' hg') = a.det a' * b.det b' := by
  simp only [combined, Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  exact splitBasis_det a a' b b' hg hg'

def from_frames (hp : Function.Surjective p)
    (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (hg : ∀ y, p (g y) = y) : Line K (LinearMap.ker p) ⊗[K] Line K W ≃ₗ[K] Line K V :=
  ((TensorProduct.congr (coordinate a) (coordinate b)).trans (TensorProduct.lid K K)).trans
    (coordinate (combined hp a b hg)).symm

theorem frame_coordinates (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (hg : ∀ y, p (g y) = y) (x : Line K (LinearMap.ker p)) (y : Line K W) :
    coordinate (combined hp a b hg) (from_frames hp a b hg (x ⊗ₜ[K] y)) =
      coordinate a x * coordinate b y := by
  simp only [from_frames, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

theorem frames_wedge (a a' : Frame K (LinearMap.ker p)) (b b' : Frame K W)
    (hg : ∀ y, p (g y) = y) (hg' : ∀ y, p (g' y) = y) :
    from_frames hp a b hg (wedge a' ⊗ₜ[K] wedge b') = wedge (combined hp a' b' hg') := by
  apply (coordinate (combined hp a b hg)).injective
  rw [frame_coordinates, coordinate_wedge, coordinate_wedge, coordinate_wedge, combined_det]

def glue (hp : Function.Surjective p) :
    Line K (LinearMap.ker p) ⊗[K] Line K W ≃ₗ[K] Line K V :=
  let h := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  from_frames hp (finBasis K _) (finBasis K _) (g := h.choose)
    (fun y => DFunLike.congr_fun h.choose_spec y)

theorem glue_wedge (a : Frame K (LinearMap.ker p)) (b : Frame K W) (hg : ∀ y, p (g y) = y) :
    glue hp (wedge a ⊗ₜ[K] wedge b) = wedge (combined hp a b hg) :=
  frames_wedge hp _ _ _ _ _ hg

theorem glue_coordinates (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (hg : ∀ y, p (g y) = y) (x : Line K (LinearMap.ker p)) (y : Line K W) :
    coordinate (combined hp a b hg) (glue hp (x ⊗ₜ[K] y)) = coordinate a x * coordinate b y := by
  conv_lhs => rw [← decompose a x, ← decompose b y, TensorProduct.smul_tmul_smul,
    map_smul, glue_wedge hp a b hg]
  rw [map_smul, coordinate_wedge, Basis.det_self, smul_eq_mul, mul_one]

theorem glue_unique (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (hg : ∀ y, p (g y) = y) :
    from_frames hp a b hg = glue hp := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  apply (coordinate (combined hp a b hg)).injective
  exact (frame_coordinates hp a b hg x y).trans (glue_coordinates hp a b hg x y).symm

theorem tensor_wedge (a : Frame K (LinearMap.ker p)) (b : Frame K W)
    (z : Line K (LinearMap.ker p) ⊗[K] Line K W) :
    ∃ c : K, z = c • (wedge a ⊗ₜ[K] wedge b) := by
  let e := (TensorProduct.congr (coordinate a) (coordinate b)).trans (TensorProduct.lid K K)
  refine ⟨e z, e.injective ?_⟩
  rw [map_smul]
  have hw : e (wedge a ⊗ₜ[K] wedge b) = 1 := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
      coordinate_wedge, Basis.det_self, one_smul]
  rw [hw, smul_eq_mul, mul_one]

variable (balls : ScalarBalls w) (full : Function.Surjective w)
include balls full

theorem isometry (hs : IsNorm w s) (hq : IsNorm w q) (hpq : IsQuotient p s q)
    (z : Line K (LinearMap.ker p) ⊗[K] Line K W) :
    norm w s (glue hpq.surjective z) =
      projective (norm w (fun x : LinearMap.ker p => s x)) (norm w q) z := by
  obtain ⟨g,hg,hg'⟩ := hs.splitting balls full p hpq
  obtain ⟨a,ha⟩ := (hs.restrict (LinearMap.ker p)).basis balls full
  obtain ⟨b,hb⟩ := hq.basis balls full
  have h : IsONB w s (combined hpq.surjective a b hg) :=
    onb_reindex (onb_split hs hpq ha hb hg hg') _
  let e := from_frames hpq.surjective a b hg
  let t := projective (K := K) (norm w (fun x : LinearMap.ker p => s x)) (norm w q)
  have H : IsNorm w (t ∘ e.symm) :=
    ((isNorm ha).projective_norm (isNorm hb) balls full).pullback e.symm.toLinearMap e.symm.injective
  have hz : (t ∘ e.symm) (wedge (combined hpq.surjective a b hg)) = 0 := by
    have hw : e (wedge a ⊗ₜ[K] wedge b) = wedge (combined hpq.surjective a b hg) :=
      frames_wedge hpq.surjective a a b b hg hg
    rw [Function.comp_apply, ← hw, LinearEquiv.symm_apply_apply]
    exact ((isNorm ha).projective_pure (isNorm hb) balls full _ _).trans
      (by rw [wedge_value ha, wedge_value hb, zero_add])
  rw [← unique h H hz, ← glue_unique hpq.surjective a b hg, Function.comp_apply]
  exact congrArg t (e.symm_apply_apply z)

theorem glue_norm (hs : IsNorm w s) (hq : IsNorm w q) (hpq : IsQuotient p s q)
    (x : Line K (LinearMap.ker p)) (y : Line K W) :
    norm w s (glue hpq.surjective (x ⊗ₜ[K] y)) =
      norm w (fun z : LinearMap.ker p => s z) x + norm w q y := by
  obtain ⟨a,ha⟩ := (hs.restrict (LinearMap.ker p)).basis balls full
  obtain ⟨b,hb⟩ := hq.basis balls full
  rw [isometry balls full hs hq hpq, (isNorm ha).projective_pure (isNorm hb) balls full]

theorem exact_value (hs : IsNorm w s) (hq : IsNorm w q) (hpq : IsQuotient p s q)
    {x : Line K (LinearMap.ker p)} {y : Line K W} (hx : x ≠ 0) (hy : y ≠ 0) :
    (norm w s (glue hpq.surjective (x ⊗ₜ[K] y))).untopD 0 =
      (norm w (fun z : LinearMap.ker p => s z) x).untopD 0 + (norm w q y).untopD 0 := by
  obtain ⟨a,ha⟩ := (hs.restrict (LinearMap.ker p)).basis balls full
  obtain ⟨b,hb⟩ := hq.basis balls full
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (mt ((isNorm ha).top x).mp hx)
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp (mt ((isNorm hb).top y).mp hy)
  rw [glue_norm balls full hs hq hpq, ← hc, ← hd, ← WithTop.coe_add,
    WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe]

omit balls full in
theorem glue_ne {x : Line K (LinearMap.ker p)} {y : Line K W} (hx : x ≠ 0) (hy : y ≠ 0) :
    glue hp (x ⊗ₜ[K] y) ≠ 0 := by
  obtain ⟨f,hf⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hg : ∀ y, p (f y) = y := fun y => DFunLike.congr_fun hf y
  let a := finBasis K (LinearMap.ker p)
  let b := finBasis K W
  have hi := (map_ne_zero_iff (coordinate a) (coordinate a).injective).mpr hx
  have hj := (map_ne_zero_iff (coordinate b) (coordinate b).injective).mpr hy
  intro hz
  have h := glue_coordinates hp a b hg x y
  rw [hz,map_zero] at h
  exact (mul_ne_zero hi hj) h.symm

end Exact

def value (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) (x : Line K V) : ℝ :=
  (norm w s x).untopD 0

variable (balls : ScalarBalls w) (full : Function.Surjective w)
include balls full

theorem value_difference (hs : IsNorm w s) (ht : IsNorm w t) {x : Line K V} (hx : x ≠ 0) :
    value w s x - value w t x = volume w s - volume w t := by
  obtain ⟨a,ha⟩ := hs.basis balls full
  obtain ⟨b,hb⟩ := ht.basis balls full
  exact difference_at ha hb x hx

theorem shift (hs : IsNorm w s) (ht : IsNorm w t) {x : Line K V} (hx : x ≠ 0)
    (d : ℝ) (h : ∀ y, (d : WithTop ℝ) + t y ≤ s y) :
    (finrank K V : ℝ) * d ≤ value w s x - value w t x := by
  obtain ⟨a,ha⟩ := hs.basis balls full
  obtain ⟨b,hb⟩ := ht.basis balls full
  have hc (i j : Fin (finrank K V)) : (d : WithTop ℝ) ≤ w (a.repr (b j) i) := by
    apply (ha _ _).mp _ i
    simpa only [onb_value hb j, add_zero] using h (b j)
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (mt ((isNorm hb).top x).mp hx)
  have he : norm w s x = (detChange w a b : WithTop ℝ) + norm w t x := by
    rw [in_frame ha, in_frame hb, coordinate_change a b, w.map_mul, detChange_coe]
  rw [value, value, he, ← hr, ← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe,
    add_sub_cancel_right]
  simpa only [Fintype.card_fin] using detChange_of_bounds w a b d hc

end LeanK6.Flag.DetLine
end
