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

public import LeanK6.SphereIntegrality.HarmonicMaps.Residue
public import LeanK6.SphereIntegrality.HarmonicMaps.Perturb

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Residue fields, shifts and dilations

Every proper ultrametric field has a finite residue field (`exists_residue`).
The norms over a field can be shifted by a constant, and the norms over a field
with the trivial absolute value can be dilated. -/
noncomputable section
namespace HarmonicMaps
open Module Finset Metric

/-- A field with the trivial absolute value. -/
@[reducible] def trivialNorm (k : Type) [Field k] : NormedField k := by
  classical
  exact
  { (inferInstance : Field k) with
    norm := fun x => if x = 0 then 0 else 1
    dist := fun x y => if x-y = 0 then 0 else 1
    dist_self := fun x => by simp
    dist_comm := fun x y => by simp only [sub_eq_zero, eq_comm]
    dist_triangle := fun x y z => by
      by_cases h : x-z = 0
      · simp only [h, ite_true]; split_ifs <;> norm_num
      · by_cases h₁ : x-y = 0
        · have : y-z ≠ 0 := fun h₂ => h (by rw [← sub_add_sub_cancel x y z, h₁, h₂, add_zero])
          simp [h, h₁, this]
        · simp only [h, h₁, ite_false]; split_ifs <;> norm_num
    eq_of_dist_eq_zero := fun {x y} h => by
      by_contra ne
      simp [sub_eq_zero, ne] at h
    dist_eq := fun x y => by simp only [neg_add_eq_sub, sub_eq_zero, eq_comm]
    norm_mul := fun x y => by
      by_cases h : x = 0
      · simp [h]
      · by_cases h' : y = 0 <;> simp [h, h'] }

theorem residue_ring (K : Type) [NormedField K] [IsUltrametricDist K] [ProperSpace K] :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (red : K → k),
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → red (x+y) = red x+red y) ∧ (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → red (x*y) = red x*red y) ∧
        (∀ x, ‖x‖ ≤ 1 → (red x = 0 ↔ ‖x‖ < 1)) ∧ ∀ a, ∃ x, ‖x‖ ≤ 1 ∧ red x = a := by
  classical
  -- the ring of integers and its maximal ideal
  let O : Subring K :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        have hx : ‖x‖ ≤ 1 := hx
        have hy : ‖y‖ ≤ 1 := hy
        change ‖x*y‖ ≤ 1
        rw [norm_mul]
        exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      one_mem' := norm_one.le
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      zero_mem' := by change ‖(0 : K)‖ ≤ 1; simp
      neg_mem' := fun {x} hx => by change ‖-x‖ ≤ 1; rw [norm_neg]; exact hx }
  let m : Ideal O :=
    { carrier := {x | ‖(x : K)‖ < 1}
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max (x : K) y).trans_lt (max_lt hx hy)
      zero_mem' := by change ‖((0 : O) : K)‖ < 1; simp
      smul_mem' := fun c x hx => by
        have hx : ‖(x : K)‖ < 1 := hx
        have hc : ‖(c : K)‖ ≤ 1 := c.2
        change ‖(c : K)*x‖ < 1
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx }
  have mm (x : O) : x ∈ m ↔ ‖(x : K)‖ < 1 := Iff.rfl
  have maxi : m.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x hJ hx xJ => ?_⟩
    · have := (mm 1).mp h
      simp at this
    · have x1 : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.mp hx)
      let y : O := ⟨(x : K)⁻¹, by change ‖(x : K)⁻¹‖ ≤ 1; rw [norm_inv, x1, inv_one]⟩
      have : y*x = 1 := Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.mp (by rw [x1]; exact one_pos)))
      rw [← this]
      exact J.mul_mem_left y xJ
  let _ : Field (O ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  let red (x : K) : O ⧸ m := if h : ‖x‖ ≤ 1 then q ⟨x, h⟩ else 0
  have rr {x : K} (h : ‖x‖ ≤ 1) : red x = q ⟨x, h⟩ := dite_eq_left h
  have rz {x : K} (h : ‖x‖ ≤ 1) : red x = 0 ↔ ‖x‖ < 1 := by
    rw [rr h, Ideal.Quotient.eq_zero_iff_mem, mm]
  have ra {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x+y) = red x+red y := by
    rw [rr hx, rr hy, rr ((IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)), ← map_add]; rfl
  have rs (a : O ⧸ m) : ∃ x, ‖x‖ ≤ 1 ∧ red x = a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨x, x.2, rr x.2⟩
  have fin : Finite (O ⧸ m) := by
    obtain ⟨t, ht, ft, cov⟩ := (isCompact_closedBall (0 : K) 1).finite_cover_balls one_pos
    refine Set.finite_univ_iff.mp ((ft.image red).subset fun a _ => ?_)
    obtain ⟨x, hx, rfl⟩ := rs a
    obtain ⟨y, hy, xy⟩ := Set.mem_iUnion₂.mp (cov (by simpa using hx))
    have y1 : ‖y‖ ≤ 1 := by simpa using ht hy
    have d : ‖x-y‖ < 1 := by rwa [← dist_eq_norm]
    refine ⟨y, hy, ?_⟩
    have := ra y1 d.le
    rw [add_sub_cancel, (rz d.le).mpr d, add_zero] at this
    exact this.symm
  refine ⟨O ⧸ m, inferInstance, fin, red, fun x y => ra, fun x y hx hy => ?_, fun x => rz, rs⟩
  have xy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [rr hx, rr hy, rr xy, ← map_mul]; rfl

theorem exists_residue (K : Type) [NormedField K] [IsUltrametricDist K] [ProperSpace K] :
    ∃ (k : Type) (_ : NormedField k) (_ : IsUltrametricDist k) (_ : Finite k), Nonempty (Residue K k) := by
  classical
  obtain ⟨k, f, fin, red, h₁, h₂, h₃, h₄⟩ := residue_ring K
  let _ : NormedField k := trivialNorm k
  have nk (a : k) : ‖a‖ = if a = 0 then 0 else 1 := by
    change (if a = 0 then (0 : ℝ) else 1) = _
    split_ifs <;> rfl
  have um : IsUltrametricDist k := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    rw [nk, nk, nk]
    by_cases h : x = 0
    · simp [h]
    · simp only [h, ite_false]
      exact le_max_of_le_left (by split_ifs <;> norm_num)
  obtain ⟨θ, θ1, θ0, hθ⟩ := value_gap (K := K) 0
  refine ⟨k, inferInstance, um, fin, ⟨⟨red, h₁, h₂, h₃, h₄, fun a ha => by rw [nk, ite_eq_right ha], -Real.log θ/4,
    by have := Real.log_neg θ0 θ1; linarith, fun x hx => ?_⟩⟩⟩
  rw [show -(4*(-Real.log θ/4)) = Real.log θ by ring, Real.exp_log θ0]
  simpa using hθ x (by simpa using hx)

/-- A field with the trivial absolute value is its own residue field. -/
def Residue.self {k : Type*} [NormedField k] (triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1) : Residue k k where
  red := id
  add _ _ _ _ := rfl
  mul _ _ _ _ := rfl
  zero x _ := ⟨fun h => by rw [show x = 0 from h, norm_zero]; exact one_pos, fun h => by
    by_contra ne
    exact h.ne (triv x ne)⟩
  surj a := ⟨a, by
    by_cases h : a = 0
    · rw [h, norm_zero]; exact zero_le_one
    · exact (triv a h).le, rfl⟩
  triv := triv
  ε := 1
  pos := one_pos
  gap x h := by
    have : x = 0 := by
      by_contra ne
      exact h.ne (triv x ne)
    rw [this, norm_zero]; exact (Real.exp_pos _).le

namespace Bld
section Shift
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}

theorem wnorm_shift (b : Basis (Fin n) K W) (u : Fin n → ℝ) (c : ℝ) (v : W) :
    wnorm b (fun i => u i+c) v = Real.exp c*wnorm b u v := by
  unfold wnorm
  rw [Real.mul_iSup_of_nonneg (Real.exp_pos _).le]
  congr 1; funext i
  rw [Real.exp_add]; ring

/-- The product with a positive constant. -/
def shift (c : ℝ) (x : Bld K W n) : Bld K W n := ⟨fun v => Real.exp c*x.val v, by
  obtain ⟨b, u, h⟩ := x.2
  exact ⟨b, fun i => u i+c, funext fun v => by rw [wnorm_shift, h]⟩⟩

theorem shift_pt (c : ℝ) (b : Basis (Fin n) K W) (u : Fin n → ℝ) : shift c (pt b u) = pt b fun i => u i+c :=
  Subtype.ext (funext fun v => (wnorm_shift b u c v).symm)

end Shift

section Dilate
variable {k : Type*} [NormedField k] [IsUltrametricDist k] (triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1) {W : Type*} [AddCommGroup W]
  [Module k W] {n : ℕ}
include triv

theorem wnorm_dilate (b : Basis (Fin n) k W) (u : Fin n → ℝ) {c : ℝ} (c0 : 0 ≤ c) {v : W} (hv : v ≠ 0) :
    wnorm b (fun i => c*u i) v = Real.exp (c*Real.log (wnorm b u v)) := by
  have ne : Nonempty (Fin n) := by
    by_contra no
    rw [not_nonempty_iff] at no
    exact hv (b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => no.elim i))
  have p := wnorm_pos b u hv
  refine le_antisymm (wnorm_le b _ (Real.exp_pos _).le fun i => ?_) ?_
  · by_cases z : b.repr v i = 0
    · rw [z, norm_zero, zero_mul]; exact (Real.exp_pos _).le
    · have := coord_le b u v i
      rw [triv _ z, one_mul] at this ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le p).mpr this) c0)
  · obtain ⟨i, hi⟩ := exists_coord b u v
    have z : b.repr v i ≠ 0 := by
      intro z
      rw [z, norm_zero, zero_mul] at hi
      exact p.ne' hi
    rw [triv _ z, one_mul] at hi
    have := coord_le b (fun i => c*u i) v i
    rw [triv _ z, one_mul] at this
    rwa [hi, Real.log_exp]

theorem dilate_unique {b b' : Basis (Fin n) k W} {u u' : Fin n → ℝ} (h : wnorm b u = wnorm b' u') {c : ℝ} (c0 : 0 ≤ c) :
    wnorm b (fun i => c*u i) = wnorm b' fun i => c*u' i := by
  funext v
  by_cases hv : v = 0
  · rw [hv, wnorm_zero, wnorm_zero]
  · rw [wnorm_dilate triv b u c0 hv, wnorm_dilate triv b' u' c0 hv, h]

omit triv in
/-- The dilation of a norm over a field with the trivial absolute value. -/
def dilate (c : ℝ) (x : Bld k W n) : Bld k W n := pt (exists_pt x).choose fun i => c*(exists_pt x).choose_spec.choose i

theorem dilate_pt {c : ℝ} (c0 : 0 ≤ c) (b : Basis (Fin n) k W) (u : Fin n → ℝ) : dilate c (pt b u) = pt b fun i => c*u i :=
  pt_eq.mpr (dilate_unique triv (pt_eq.mp (exists_pt (pt b u)).choose_spec.choose_spec).symm c0)

theorem dilate_dist {c : ℝ} (c0 : 0 ≤ c) (x y : Bld k W n) : dist (dilate c x) (dilate c y) = c*dist x y := by
  obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
  rw [dilate_pt triv c0, dilate_pt triv c0, dist_pt, dist_pt]
  have (S : ℝ) : c*Real.sqrt S = Real.sqrt (c^2*S) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0]
  rw [this, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem dilate_mid [ProperSpace k] {c : ℝ} (c0 : 0 ≤ c) (x y : Bld k W n) :
    dilate c (mid x y) = mid (dilate c x) (dilate c y) := by
  obtain ⟨b, u, v, rfl, rfl⟩ := exists_common x y
  rw [dilate_pt triv c0, dilate_pt triv c0, mid_pt, mid_pt, dilate_pt triv c0]
  congr 1; funext i; ring
end Dilate
end Bld
end HarmonicMaps
