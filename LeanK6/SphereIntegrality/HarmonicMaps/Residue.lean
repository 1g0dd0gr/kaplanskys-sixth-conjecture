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

public import LeanK6.SphereIntegrality.HarmonicMaps.Building

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Reduction to the residue field

The norms near a vertex are the norms over the residue field with the trivial
absolute value. The reduction `Residue.map` preserves distances and midpoints. -/
noncomputable section
namespace HarmonicMaps
open Module Finset

/-- A residue field. For a field with the trivial absolute value it can be the field itself. -/
structure Residue (K k : Type*) [NormedField K] [NormedField k] where
  red : K → k
  add : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → red (x+y) = red x+red y
  mul : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → red (x*y) = red x*red y
  zero : ∀ x, ‖x‖ ≤ 1 → (red x = 0 ↔ ‖x‖ < 1)
  surj : ∀ a, ∃ x, ‖x‖ ≤ 1 ∧ red x = a
  triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1
  ε : ℝ
  pos : 0 < ε
  gap : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ Real.exp (-(4*ε))

namespace Residue
variable {K k : Type*} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k] (r : Residue K k)
  {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ} (b₀ : Basis (Fin n) K W)

theorem red_zero : r.red 0 = 0 := (r.zero 0 (by simp)).mpr (by simp)

theorem red_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 ∧ r.red (∑ i ∈ s, f i) = ∑ i ∈ s, r.red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r.red_zero]
  | insert a s ha ih =>
    obtain ⟨i₁, i₂⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    have ha' := h a (mem_insert_self a s)
    rw [sum_insert ha, sum_insert ha]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' i₁), by rw [r.add _ _ ha' i₁, i₂]⟩

theorem red_norm {x : K} (h : ‖x‖ ≤ 1) : ‖r.red x‖ ≤ ‖x‖ := by
  by_cases z : r.red x = 0
  · rw [z, norm_zero]; exact norm_nonneg _
  · rw [r.triv _ z]
    by_contra! no
    exact z ((r.zero x h).mpr no)

/-- The reduction of a vector. -/
def rv (v : W) (j : Fin n) : k := r.red (b₀.repr v j)

theorem coord_one {v : W} (h : wnorm b₀ 0 v ≤ 1) (j : Fin n) : ‖b₀.repr v j‖ ≤ 1 := by
  have := (coord_le b₀ 0 v j).trans h
  simpa using this

theorem rv_sum {F : Fin n → W} (hF : ∀ i, wnorm b₀ 0 (F i) ≤ 1) {c : Fin n → K} (hc : ∀ i, ‖c i‖ ≤ 1) :
    r.rv b₀ (∑ i, c i • F i) = ∑ i, r.red (c i) • r.rv b₀ (F i) := by
  funext j
  have m (i) : ‖c i*b₀.repr (F i) j‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hc i) (coord_one b₀ (hF i) j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [rv, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, Pi.smul_apply]
  rw [(r.red_sum _ _ fun i _ => m i).2]
  exact sum_congr rfl fun i _ => r.mul _ _ (hc i) (coord_one b₀ (hF i) j)

/-- A lift of a vector. -/
def lift (a : Fin n → k) : W := ∑ j, (r.surj (a j)).choose • b₀ j

theorem lift_one (a : Fin n → k) : wnorm b₀ 0 (r.lift b₀ a) ≤ 1 := by
  refine wnorm_sum_le b₀ 0 _ _ zero_le_one fun j _ => ?_
  rw [wnorm_smul, wnorm_basis, Pi.zero_apply, Real.exp_zero, mul_one]
  exact (r.surj (a j)).choose_spec.1

theorem rv_lift (a : Fin n → k) : r.rv b₀ (r.lift b₀ a) = a := by
  funext j
  rw [rv, lift, b₀.repr_sum_self]
  exact (r.surj (a j)).choose_spec.2

/-- A frame of the central norm. -/
def Uni (F : Basis (Fin n) K W) : Prop := wnorm b₀ 0 = wnorm F 0

theorem Uni.one {F : Basis (Fin n) K W} (h : Uni b₀ F) (i : Fin n) : wnorm b₀ 0 (F i) = 1 := by
  rw [show wnorm b₀ 0 = wnorm F 0 from h, wnorm_basis, Pi.zero_apply, Real.exp_zero]

theorem reduced_basis {F : Basis (Fin n) K W} (h : Uni b₀ F) :
    ∃ e : Basis (Fin n) k (Fin n → k), ∀ i, e i = r.rv b₀ (F i) := by
  have li : LinearIndependent k fun i => r.rv b₀ (F i) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    choose c hc ca using fun i => r.surj (a i)
    have s := r.rv_sum b₀ (F := F) (fun i => (h.one b₀ i).le) hc
    simp only [ca] at s
    rw [ha] at s
    have ne : Nonempty (Fin n) := ⟨i⟩
    have le : wnorm b₀ 0 (∑ i, c i • F i) ≤ 1 := wnorm_sum_le b₀ 0 _ _ zero_le_one fun i _ => by
      rw [wnorm_smul, h.one b₀, mul_one]; exact hc i
    have lt : wnorm b₀ 0 (∑ i, c i • F i) < 1 := by
      obtain ⟨m, hm⟩ := exists_coord b₀ 0 (∑ i, c i • F i)
      rw [hm, Pi.zero_apply, Real.exp_zero, mul_one]
      exact (r.zero _ (coord_one b₀ le m)).mp (congrFun s m)
    rw [show wnorm b₀ 0 = wnorm F 0 from h] at lt
    have := (coord_le F 0 (∑ i, c i • F i) i).trans_lt lt
    rw [F.repr_sum_self, Pi.zero_apply, Real.exp_zero, mul_one] at this
    rw [← ca]
    exact (r.zero _ (hc i)).mpr this
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ li (by simp), fun i => by
    simp [basisOfLinearIndependentOfCardEqFinrank']⟩

/-- The reduction of a frame. -/
def rb {F : Basis (Fin n) K W} (h : Uni b₀ F) : Basis (Fin n) k (Fin n → k) := (r.reduced_basis b₀ h).choose

theorem rb_apply {F : Basis (Fin n) K W} (h : Uni b₀ F) (i : Fin n) : r.rb b₀ h i = r.rv b₀ (F i) :=
  (r.reduced_basis b₀ h).choose_spec i

/-- The reduced norm of a reduced vector is the norm of the vector. -/
theorem reduced_norm {F : Basis (Fin n) K W} (h : Uni b₀ F) {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ r.ε) {v : W}
    (hv : wnorm b₀ 0 v ≤ 1) (ne : r.rv b₀ v ≠ 0) : wnorm (r.rb b₀ h) u (r.rv b₀ v) = wnorm F u v := by
  have cF (i) : ‖F.repr v i‖ ≤ 1 := by
    rw [show wnorm b₀ 0 = wnorm F 0 from h] at hv
    exact coord_one F hv i
  have co (i) : (r.rb b₀ h).repr (r.rv b₀ v) i = r.red (F.repr v i) := by
    have s := r.rv_sum b₀ (F := F) (fun i => (h.one b₀ i).le) cF
    rw [F.sum_repr] at s
    rw [s]
    simp only [← r.rb_apply b₀ h]
    rw [(r.rb b₀ h).repr_sum_self]
  refine le_antisymm (wnorm_le _ u (wnorm_nonneg _ _ _) fun i => ?_) (wnorm_le _ u (wnorm_nonneg _ _ _) fun i => ?_)
  · rw [co]
    exact (mul_le_mul_of_nonneg_right (r.red_norm (cF i)) (Real.exp_pos _).le).trans (coord_le F u v i)
  · by_cases z : r.red (F.repr v i) = 0
    · obtain ⟨m, hm⟩ : ∃ m, r.red (F.repr v m) ≠ 0 := by
        by_contra! no
        refine ne ((r.rb b₀ h).repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_))
        rw [co, no]; rfl
      have a := coord_le (r.rb b₀ h) u (r.rv b₀ v) m
      rw [co, r.triv _ hm, one_mul] at a
      refine le_trans ?_ a
      refine (mul_le_mul_of_nonneg_right (r.gap _ ((r.zero _ (cF i)).mp z)) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [(abs_le.mp (hu i)).2, (abs_le.mp (hu m)).1, r.pos]
    · have a := coord_le (r.rb b₀ h) u (r.rv b₀ v) i
      rw [co, r.triv _ z, one_mul] at a
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (cF i)).trans a

theorem reduced_unique {F G : Basis (Fin n) K W} (h : Uni b₀ F) (h' : Uni b₀ G) {u w : Fin n → ℝ}
    (hu : ∀ i, |u i| ≤ r.ε) (hw : ∀ i, |w i| ≤ r.ε) (eq : wnorm F u = wnorm G w) :
    wnorm (r.rb b₀ h) u = wnorm (r.rb b₀ h') w := by
  funext a
  by_cases z : a = 0
  · rw [z, wnorm_zero, wnorm_zero]
  have l := r.rv_lift b₀ a
  rw [← l] at z
  rw [← l, r.reduced_norm b₀ h hu (r.lift_one b₀ a) z, r.reduced_norm b₀ h' hw (r.lift_one b₀ a) z, eq]

/-- Two norms near the central one have a common frame of the central norm. -/
theorem uni_common {x y : Bld K W n} (hx : dist x (Bld.pt b₀ 0) ≤ r.ε) (hy : dist y (Bld.pt b₀ 0) ≤ r.ε) :
    ∃ (F : Basis (Fin n) K W) (u w : Fin n → ℝ), Uni b₀ F ∧ x = Bld.pt F u ∧ y = Bld.pt F w ∧ (∀ i, |u i| ≤ r.ε) ∧
      ∀ i, |w i| ≤ r.ε := by
  obtain ⟨G, u₁, w₁, h, h'⟩ := Bld.exists_common x y
  have ex (i) : ∃ d : K, d ≠ 0 ∧ ‖d‖*wnorm b₀ 0 (G i) = 1 := by
    have ne : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨m, hm⟩ := exists_coord b₀ 0 (G i)
    rw [Pi.zero_apply, Real.exp_zero, mul_one] at hm
    have p := wnorm_pos b₀ 0 (G.ne_zero i)
    rw [hm] at p ⊢
    exact ⟨(b₀.repr (G i) m)⁻¹, inv_ne_zero (norm_pos_iff.mp p), by rw [norm_inv, inv_mul_cancel₀ p.ne']⟩
  choose d d0 hd using ex
  let F := G.unitsSMul fun i => Units.mk0 (d i) (d0 i)
  have eF (i) : F i = d i • G i := by simp [F, Basis.unitsSMul_apply, Units.smul_def]
  have re (u : Fin n → ℝ) : wnorm G u = wnorm F fun i => u i+Real.log ‖d i‖ := by
    refine wnorm_eq_of F _ fun c => ?_
    simp only [eF, smul_smul]
    rw [wnorm_comb]
    congr 1; funext i
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (d0 i)), norm_mul]; ring
  have n1 (i) : wnorm b₀ 0 (F i) = 1 := by rw [eF, wnorm_smul, hd]
  have bd {z : Bld K W n} (hz : dist z (Bld.pt b₀ 0) ≤ r.ε) {u : Fin n → ℝ} (e : z.val = wnorm F u) (i) : |u i| ≤ r.ε := by
    have a₁ := (Bld.val_le z (Bld.pt b₀ 0) (F i)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) (wnorm_nonneg _ _ _))
    have a₂ := (Bld.val_le (Bld.pt b₀ 0) z (F i))
    rw [dist_comm] at a₂
    have a₂ := a₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) (by rw [e]; exact wnorm_nonneg _ _ _))
    change _ ≤ _*wnorm b₀ 0 (F i) at a₁
    change wnorm b₀ 0 (F i) ≤ _ at a₂
    rw [n1, mul_one, e, wnorm_basis, Real.exp_le_exp] at a₁
    rw [n1, e, wnorm_basis, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp] at a₂
    exact abs_le.mpr ⟨by linarith, a₁⟩
  have hx' : x.val = wnorm F fun i => u₁ i+Real.log ‖d i‖ := (congrArg Subtype.val h).trans (re u₁)
  have hy' : y.val = wnorm F fun i => w₁ i+Real.log ‖d i‖ := (congrArg Subtype.val h').trans (re w₁)
  refine ⟨F, _, _, ?_, Subtype.ext hx', Subtype.ext hy', bd hx hx', bd hy hy'⟩
  -- the frame is a frame of the central norm
  funext v
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · simp [wnorm]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← F.sum_repr v]
    refine wnorm_sum_le b₀ 0 _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
    rw [wnorm_smul, n1, mul_one]
    have := coord_le F 0 v i
    simpa using this
  · by_cases v0 : v = 0
    · rw [v0, wnorm_zero, wnorm_zero]
    obtain ⟨m, hm⟩ := exists_coord F 0 v
    obtain ⟨l, hl⟩ := exists_coord b₀ 0 v
    have pm := wnorm_pos F 0 v0
    rw [hm] at pm ⊢
    rw [hl]
    simp only [Pi.zero_apply, Real.exp_zero, mul_one] at pm ⊢
    by_contra! no
    have q : ‖b₀.repr v l*(F.repr v m)⁻¹‖ < 1 := by rwa [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one pm]
    have g := r.gap _ q
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ pm] at g
    have a₁ := coord_le F (fun i => u₁ i+Real.log ‖d i‖) v m
    rw [← hx'] at a₁
    have a₂ := (Bld.val_le x (Bld.pt b₀ 0) v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (wnorm_nonneg _ _ _))
    change _ ≤ _*wnorm b₀ 0 v at a₂
    rw [hl, Pi.zero_apply, Real.exp_zero, mul_one] at a₂
    have a₃ := (abs_le.mp (bd hx hx' m)).1
    have a₄ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a₃) pm.le
    have a₅ := (a₄.trans a₁).trans (a₂.trans (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le))
    rw [← mul_assoc, ← Real.exp_add, mul_comm] at a₅
    have := Real.exp_le_exp.mp (le_of_mul_le_mul_right a₅ pm)
    linarith [r.pos]

open Classical in
/-- The reduction of the norms near the central one. -/
def map (x : Bld K W n) : Bld k (Fin n → k) n :=
  if h : ∃ (F : Basis (Fin n) K W) (u : Fin n → ℝ), Uni b₀ F ∧ x = Bld.pt F u ∧ ∀ i, |u i| ≤ r.ε then
    Bld.pt (r.rb b₀ h.choose_spec.choose_spec.1) h.choose_spec.choose else Bld.pt (Pi.basisFun k (Fin n)) 0

theorem map_pt {F : Basis (Fin n) K W} (h : Uni b₀ F) {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ r.ε) :
    r.map b₀ (Bld.pt F u) = Bld.pt (r.rb b₀ h) u := by
  have e : ∃ (G : Basis (Fin n) K W) (w : Fin n → ℝ), Uni b₀ G ∧ Bld.pt F u = Bld.pt G w ∧ ∀ i, |w i| ≤ r.ε :=
    ⟨F, u, h, rfl, hu⟩
  rw [map, dite_eq_left e]
  have s := e.choose_spec.choose_spec
  exact Bld.pt_eq.mpr (r.reduced_unique b₀ s.1 h s.2.2 hu (Bld.pt_eq.mp s.2.1).symm)

/-- The reduction preserves distances. -/
theorem map_dist {x y : Bld K W n} (hx : dist x (Bld.pt b₀ 0) ≤ r.ε) (hy : dist y (Bld.pt b₀ 0) ≤ r.ε) :
    dist (r.map b₀ x) (r.map b₀ y) = dist x y := by
  obtain ⟨F, u, w, h, rfl, rfl, hu, hw⟩ := r.uni_common b₀ hx hy
  rw [r.map_pt b₀ h hu, r.map_pt b₀ h hw, Bld.dist_pt, Bld.dist_pt]

/-- The reduction preserves midpoints. -/
theorem map_mid [ProperSpace K] [ProperSpace k] {x y : Bld K W n} (hx : dist x (Bld.pt b₀ 0) ≤ r.ε)
    (hy : dist y (Bld.pt b₀ 0) ≤ r.ε) : r.map b₀ (mid x y) = mid (r.map b₀ x) (r.map b₀ y) := by
  obtain ⟨F, u, w, h, rfl, rfl, hu, hw⟩ := r.uni_common b₀ hx hy
  rw [r.map_pt b₀ h hu, r.map_pt b₀ h hw, Bld.mid_pt, Bld.mid_pt, r.map_pt b₀ h fun i => ?_]
  have a := abs_le.mp (hu i)
  have b := abs_le.mp (hw i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Residue
end HarmonicMaps
