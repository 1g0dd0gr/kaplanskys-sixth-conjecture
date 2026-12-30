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

public import LeanK6.SphereIntegrality.HarmonicMaps.Dilate
public import LeanK6.SphereIntegrality.HarmonicMaps.Exact

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Lifting a direct sum from the residue field

A direct sum over the residue field lifts to a direct sum over the field, and
near the vertex the volumes of the blocks are the same (`Residue.lift_sum`). -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum

theorem span_internal {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι] {κ : ι → ℕ}
    (B : Basis (Σ a, Fin (κ a)) K W) :
    IsInternal fun a => Submodule.span K (Set.range fun i : Fin (κ a) => B ⟨a, i⟩) := by
  have e (a) : Set.range (fun i : Fin (κ a) => B ⟨a, i⟩) = B '' {j | j.1 = a} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨a, i⟩, rfl, rfl⟩
    · rintro ⟨⟨a', i⟩, h, rfl⟩
      have h : a' = a := h
      subst h
      exact ⟨i, rfl⟩
  simp only [e]
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.mpr fun a => ?_
    have : ⨆ c, ⨆ (_ : c ≠ a), Submodule.span K (B '' {j | j.1 = c}) ≤ Submodule.span K (B '' {j | j.1 ≠ a}) := by
      refine iSup₂_le fun c hc => Submodule.span_mono (Set.image_mono fun i hi => ?_)
      have hi : i.1 = c := hi
      change i.1 ≠ a
      rwa [hi]
    refine (B.linearIndependent.disjoint_span_image ?_).mono_right this
    exact Set.disjoint_left.mpr fun i hi hi' => hi' hi
  · refine eq_top_iff.mpr (B.span_eq.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i.1 (Submodule.subset_span ⟨i, rfl, rfl⟩)

namespace Residue
variable {K k : Type} [NormedField K] [NormedField k] [IsUltrametricDist K] [IsUltrametricDist k] (r : Residue K k)
  {W : Type} [AddCommGroup W] [Module K W] {n : ℕ} (b₀ : Basis (Fin n) K W)

theorem red_one : r.red 1 = 1 := by
  have h : r.red 1 ≠ 0 := fun h => by
    have := (r.zero 1 norm_one.le).mp h
    rw [norm_one] at this
    exact lt_irrefl _ this
  have := r.mul 1 1 norm_one.le norm_one.le
  rw [mul_one] at this
  exact (mul_eq_left₀ h).mp this.symm

theorem red_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 ∧ r.red (∏ i ∈ s, f i) = ∏ i ∈ s, r.red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r.red_one]
  | insert a s ha ih =>
    obtain ⟨i₁, i₂⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    have ha' := h a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha]
    refine ⟨?_, by rw [r.mul _ _ ha' i₁, i₂]⟩
    rw [norm_mul]
    exact (mul_le_mul ha' i₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem red_neg {x : K} (hx : ‖x‖ ≤ 1) : r.red (-x) = -r.red x := by
  have := r.add x (-x) hx (by rwa [norm_neg])
  rw [add_neg_cancel, r.red_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem red_det {j : ℕ} (M : Matrix (Fin j) (Fin j) K) (h : ∀ i l, ‖M i l‖ ≤ 1) :
    ‖M.det‖ ≤ 1 ∧ r.red M.det = (M.map r.red).det := by
  have t (σ : Equiv.Perm (Fin j)) : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ 1 ∧
      r.red (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = Equiv.Perm.sign σ • ∏ i, r.red (M (σ i) i) := by
    obtain ⟨p₁, p₂⟩ := r.red_prod univ (fun i => M (σ i) i) fun i _ => h _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s
    · rw [s, one_smul, one_smul]; exact ⟨p₁, p₂⟩
    · rw [s, Units.neg_smul, Units.neg_smul, one_smul, one_smul, norm_neg, r.red_neg p₁, p₂]
      exact ⟨p₁, rfl⟩
  obtain ⟨s₁, s₂⟩ := r.red_sum univ (fun σ : Equiv.Perm (Fin j) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) fun σ _ => (t σ).1
  rw [Matrix.det_apply, Matrix.det_apply]
  exact ⟨s₁, s₂.trans (sum_congr rfl fun σ _ => (t σ).2)⟩

/-- The lift of a basis is a frame of the central norm. -/
theorem lift_basis {J : Type} [Fintype J] (e : Basis J k (Fin n → k)) :
    ∃ B : Basis J K W, (∀ j, B j = r.lift b₀ (e j)) ∧ wnorm b₀ 0 = wnorm B 0 := by
  have key (c : J → K) : wnorm b₀ 0 (∑ j, c j • r.lift b₀ (e j)) = ⨆ j, ‖c j‖*Real.exp ((0 : J → ℝ) j) := by
    simp only [Pi.zero_apply, Real.exp_zero, mul_one]
    by_cases c0 : c = 0
    · subst c0
      simp [wnorm_zero]
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! no
      exact c0 (funext no)
    have ne : Nonempty J := ⟨j⟩
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun j => ‖c j‖) univ_nonempty
    have m0 : c m ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (hm j (mem_univ j)))
    have sup : ⨆ j, ‖c j‖ = ‖c m‖ := le_antisymm (ciSup_le fun j => hm j (mem_univ j))
      (le_ciSup (f := fun j => ‖c j‖) (Set.finite_range _).bddAbove m)
    have e₁ : ∑ j, c j • r.lift b₀ (e j) = c m • ∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j) := by
      rw [smul_sum]
      exact sum_congr rfl fun j _ => by rw [smul_smul, mul_inv_cancel_left₀ m0]
    have c1 (j) : ‖(c m)⁻¹*c j‖ ≤ 1 := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr m0), mul_one]
      exact hm j (mem_univ j)
    have le : wnorm b₀ 0 (∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j)) ≤ 1 := wnorm_sum_le b₀ 0 _ _ zero_le_one fun j _ => by
      rw [wnorm_smul]
      exact (mul_le_mul (c1 j) (r.lift_one b₀ _) (wnorm_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1)
    have eq : wnorm b₀ 0 (∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j)) = 1 := by
      refine le_antisymm le ?_
      by_contra! lt
      have z : r.rv b₀ (∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j)) = 0 := by
        funext l
        refine (r.zero _ (coord_one b₀ le l)).mpr (lt_of_le_of_lt ?_ lt)
        simpa using coord_le b₀ 0 (∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j)) l
      have s : r.rv b₀ (∑ j, ((c m)⁻¹*c j) • r.lift b₀ (e j)) = ∑ j, r.red ((c m)⁻¹*c j) • e j := by
        funext l
        have mm (j) : ‖((c m)⁻¹*c j)*b₀.repr (r.lift b₀ (e j)) l‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul (c1 j) (coord_one b₀ (r.lift_one b₀ _) l) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        rw [rv, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
        simp only [map_smul, _root_.smul_apply, smul_eq_mul, Pi.smul_apply]
        rw [(r.red_sum _ _ fun j _ => mm j).2]
        refine sum_congr rfl fun j _ => ?_
        rw [r.mul _ _ (c1 j) (coord_one b₀ (r.lift_one b₀ _) l)]
        congr 1
        exact congrFun (r.rv_lift b₀ (e j)) l
      rw [s] at z
      have := Fintype.linearIndependent_iff.mp e.linearIndependent _ z m
      rw [inv_mul_cancel₀ m0, r.red_one] at this
      exact one_ne_zero this
    rw [e₁, wnorm_smul, eq, mul_one, sup]
  have li : LinearIndependent K fun j => r.lift b₀ (e j) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have := key c
    rw [hc, wnorm_zero] at this
    have le := le_ciSup (f := fun j => ‖c j‖*Real.exp ((0 : J → ℝ) j)) (Set.finite_range _).bddAbove i
    rw [← this] at le
    by_contra z
    exact absurd le (not_le.mpr (mul_pos (norm_pos_iff.mpr z) (Real.exp_pos _)))
  have fd : FiniteDimensional K W := b₀.finiteDimensional_of_finite
  let B := basisOfLinearIndependentOfCardEqFinrank' _ li (by
    rw [finrank_eq_card_basis b₀, Fintype.card_fin, ← finrank_eq_card_basis e, finrank_pi, Fintype.card_fin])
  have hB (j) : B j = r.lift b₀ (e j) := by simp [B, basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨B, hB, wnorm_eq_of B 0 fun c => by simp only [hB, key]⟩

/-- The size of a wedge of lifts near the central norm. -/
theorem fam_red {F : Basis (Fin n) K W} (h : Uni b₀ F) {j : ℕ} {u : Fin n → ℝ} (hu : ∀ i, (j : ℝ)*|u i| ≤ r.ε)
    (y : Fin j → Fin n → k) (li : LinearIndependent k y) :
    fam (r.rb b₀ h) u y = fam F u fun i => r.lift b₀ (y i) := by
  have cF (i l) : ‖F.repr (r.lift b₀ (y i)) l‖ ≤ 1 := by
    have := r.lift_one b₀ (y i)
    rw [show wnorm b₀ 0 = wnorm F 0 from h] at this
    exact coord_one F this l
  have co (i l) : (r.rb b₀ h).repr (y i) l = r.red (F.repr (r.lift b₀ (y i)) l) := by
    have s := r.rv_sum b₀ (F := F) (fun i => (h.one b₀ i).le) (cF i)
    rw [F.sum_repr, r.rv_lift] at s
    conv_lhs => rw [s]
    simp only [← r.rb_apply b₀ h]
    rw [(r.rb b₀ h).repr_sum_self]
  have dt (f : Fin j → Fin n) : ‖(slice F (fun i => r.lift b₀ (y i)) f).det‖ ≤ 1 ∧
      r.red (slice F (fun i => r.lift b₀ (y i)) f).det = (slice (r.rb b₀ h) y f).det := by
    obtain ⟨d₁, d₂⟩ := r.red_det (slice F (fun i => r.lift b₀ (y i)) f) fun i l => cF l (f i)
    refine ⟨d₁, d₂.trans ?_⟩
    congr 1
    ext i l
    exact (co l (f i)).symm
  have su (f : Fin j → Fin n) : |∑ a, u (f a)| ≤ r.ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rcases Nat.eq_zero_or_pos j with z | p
    · subst z; simpa using r.pos.le
    have p : (0 : ℝ) < j := Nat.cast_pos.mpr p
    calc ∑ a, |u (f a)| ≤ ∑ _a : Fin j, r.ε/j := sum_le_sum fun a _ => (le_div_iff₀ p).mpr (by rw [mul_comm]; exact hu _)
      _ = r.ε := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  -- a minor which does not vanish
  obtain ⟨g, hg⟩ : ∃ g, (slice (r.rb b₀ h) y g).det ≠ 0 := by
    by_contra! no
    have := (lvol_restrict (Basis.span li) (r.rb b₀ h) u).1
    simp only [Basis.span_apply] at this
    refine this.ne' ?_
    simp [fam, no]
  refine le_antisymm (Real.iSup_le (fun f => ?_) (fam_nonneg _ _ _)) (Real.iSup_le (fun f => ?_) (fam_nonneg _ _ _))
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (fam_ge F u _ f)
    rw [← (dt f).2]
    exact r.red_norm (dt f).1
  · by_cases z : r.red (slice F (fun i => r.lift b₀ (y i)) f).det = 0
    · refine le_trans ?_ (fam_ge (r.rb b₀ h) u y g)
      rw [r.triv _ hg, one_mul]
      refine (mul_le_mul_of_nonneg_right (r.gap _ ((r.zero _ (dt f).1).mp z)) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [(abs_le.mp (su f)).2, (abs_le.mp (su g)).1, r.pos]
    · refine le_trans ?_ (fam_ge (r.rb b₀ h) u y f)
      rw [← (dt f).2, r.triv _ z]
      exact mul_le_mul_of_nonneg_right (dt f).1 (Real.exp_pos _).le

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A direct sum over the residue field lifts, and near the vertex the volumes of the blocks are the same. -/
theorem lift_sum {V : ι → Submodule k (Fin n → k)} (hV : IsInternal V) {κ : ι → ℕ}
    (β : ∀ a, Basis (Fin (κ a)) k (V a)) :
    ∃ (V' : ι → Submodule K W) (hV' : IsInternal V') (β' : ∀ a, Basis (Fin (κ a)) K (V' a)),
      wnorm b₀ 0 = wnorm (hV'.collectedBasis β') 0 ∧ ∀ x : Bld K W n, (n : ℝ)*dist x (Bld.pt b₀ 0) ≤ r.ε →
        dist x (Bld.pt b₀ 0) ≤ r.ε → ∀ a, bvol β' x.val a = bvol β (r.map b₀ x).val a := by
  obtain ⟨B, hB, hN⟩ := r.lift_basis b₀ (hV.collectedBasis β)
  let V' (a : ι) : Submodule K W := Submodule.span K (Set.range fun i : Fin (κ a) => B ⟨a, i⟩)
  have hV' : IsInternal V' := span_internal B
  have li (a) : LinearIndependent K fun i : Fin (κ a) => B ⟨a, i⟩ :=
    B.linearIndependent.comp (fun i : Fin (κ a) => (⟨a, i⟩ : Σ a, Fin (κ a))) fun i i' h => by simpa using h
  let β' (a) : Basis (Fin (κ a)) K (V' a) := Basis.span (li a)
  have eβ (a i) : (β' a i : W) = B ⟨a, i⟩ := congrArg Subtype.val (Basis.span_apply (li a) i)
  have eB : hV'.collectedBasis β' = B := by
    ext i
    rw [hV'.collectedBasis_coe]
    exact eβ i.1 i.2
  refine ⟨V', hV', β', by rw [eB]; exact hN, fun x hn hx a => ?_⟩
  obtain ⟨F, u, w, h, e, -, hu, -⟩ := r.uni_common b₀ hx hx
  have hun (i) : (κ a : ℝ)*|u i| ≤ r.ε := by
    refine le_trans ?_ hn
    have d : dist x (Bld.pt b₀ 0) = Real.sqrt (∑ i, (u i)^2) := by
      have : Bld.pt b₀ 0 = Bld.pt F 0 := Subtype.ext h
      rw [this, e, dist_comm, Bld.dist_pt]
      simp only [Pi.zero_apply, sub_zero]
    have u1 : |u i| ≤ dist x (Bld.pt b₀ 0) := by
      rw [d]
      exact Real.abs_le_sqrt (single_le_sum (f := fun i => (u i)^2) (fun i _ => sq_nonneg _) (mem_univ i))
    have kn : κ a ≤ n := by
      have := (V a).finrank_le
      rwa [finrank_eq_card_basis (β a), Fintype.card_fin, finrank_pi, Fintype.card_fin] at this
    exact mul_le_mul (Nat.cast_le.mpr kn) u1 (abs_nonneg _) (Nat.cast_nonneg _)
  have l₁ : bvol β' x.val a = Real.log (fam F u fun i => (β' a i : W)) := by
    rw [e]; exact (lvol_restrict (β' a) F u).2
  have l₂ : bvol β (r.map b₀ x).val a = Real.log (fam (r.rb b₀ h) u fun i => (β a i : Fin n → k)) := by
    rw [e, r.map_pt b₀ h hu]; exact (lvol_restrict (β a) (r.rb b₀ h) u).2
  have li' : LinearIndependent k fun i => (β a i : Fin n → k) :=
    (β a).linearIndependent.map' (V a).subtype (Submodule.ker_subtype _)
  rw [l₁, l₂, r.fam_red b₀ h hun _ li']
  congr 2
  funext i
  rw [eβ, hB, hV.collectedBasis_coe]

end Residue

namespace Bld
variable {k : Type} [NormedField k] [IsUltrametricDist k] (triv : ∀ a : k, a ≠ 0 → ‖a‖ = 1) {W : Type}
  [AddCommGroup W] [Module k W] {n : ℕ}
include triv

theorem vol_dilate {j : ℕ} {F : Submodule k W} (β : Basis (Fin j) k F) {c : ℝ} (c0 : 0 ≤ c) (x : Bld k W n) :
    vol β (dilate c x) = c*vol β x := by
  obtain ⟨b, u, rfl⟩ := exists_pt x
  rw [dilate_pt triv c0, vol_pt, vol_pt]
  have p := (lvol_restrict β b u).1
  have p' := (lvol_restrict β b fun i => c*u i).1
  have ne : Nonempty (Fin j → Fin n) := by
    by_contra no
    rw [not_nonempty_iff] at no
    rw [fam, Real.iSup_of_isEmpty] at p
    exact lt_irrefl _ p
  have nz {u : Fin n → ℝ} {f : Fin j → Fin n} (p : 0 < fam b u fun i => (β i : W))
      (hf : fam b u (fun i => (β i : W)) = ‖(slice b (fun i => (β i : W)) f).det‖*Real.exp (∑ a, u (f a))) :
      ‖(slice b (fun i => (β i : W)) f).det‖ = 1 := triv _ fun z => by
    rw [hf, z, norm_zero, zero_mul] at p
    exact lt_irrefl _ p
  obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite (f := fun f : Fin j → Fin n => ‖(slice b (fun i => (β i : W)) f).det‖*Real.exp (∑ a, u (f a)))
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun f : Fin j → Fin n => ‖(slice b (fun i => (β i : W)) f).det‖*Real.exp (∑ a, c*u (f a)))
  have hf : fam b u (fun i => (β i : W)) = _ := hf.symm
  have hg : fam b (fun i => c*u i) (fun i => (β i : W)) = _ := hg.symm
  have f1 := nz p hf
  have g1 := nz p' hg
  have a₁ := fam_ge b u (fun i => (β i : W)) g
  have a₂ := fam_ge b (fun i => c*u i) (fun i => (β i : W)) f
  rw [g1, one_mul, hf, f1, one_mul, Real.exp_le_exp] at a₁
  rw [f1, one_mul, hg, g1, one_mul, Real.exp_le_exp, ← mul_sum, ← mul_sum] at a₂
  rw [hf, hg, f1, g1, one_mul, one_mul, Real.log_exp, Real.log_exp, ← mul_sum]
  exact le_antisymm (mul_le_mul_of_nonneg_left a₁ c0) a₂
end Bld
end HarmonicMaps
