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

public import LeanK6.SphereIntegrality.HarmonicMaps.Exact
public import LeanK6.SphereIntegrality.HarmonicMaps.Lift
public import LeanK6.SphereIntegrality.HarmonicMaps.Perturb
public import LeanK6.SphereIntegrality.HarmonicMaps.Close

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Direct sums and the norms of the blocks

The restriction of a split norm to the blocks, normalized volume, and the two
cases for the weights of a norm: either the norm is a multiple of a vertex, or
all near norms are split by one direct sum. -/
noncomputable section
namespace HarmonicMaps
open Module Finset DirectSum

section Along
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

/-- The restriction of a norm to a subspace. -/
def Bld.res {F : Submodule K W} {j : ℕ} (β : Basis (Fin j) K F) (x : Bld K W n) : Bld K F j :=
  ⟨fun v => x.val v, by
    obtain ⟨b, u, h⟩ := x.2
    obtain ⟨y, w, h'⟩ := restrict_split b u F β
    exact ⟨y, w, funext fun v => by rw [h, h']⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}

theorem coll_part (y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ) (v : ∀ a, V a) (a : ι) :
    wnorm (hV.collectedBasis y) w (v a) ≤ wnorm (hV.collectedBasis y) w (∑ c, (v c : W)) := by
  let c (i : Σ a, Fin (κ a)) : K := (y i.1).repr (v i.1) i.2
  have e (a) : (v a : W) = ∑ i, c ⟨a, i⟩ • hV.collectedBasis y ⟨a, i⟩ := by
    conv_lhs => rw [← (y a).sum_repr (v a)]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hV.collectedBasis_coe]; rfl
  have s : ∑ a, (v a : W) = ∑ i, c i • hV.collectedBasis y i := by
    rw [Fintype.sum_sigma]; exact sum_congr rfl fun a _ => e a
  rw [s]
  conv_lhs => rw [e a]
  refine wnorm_sum_le _ w _ _ (wnorm_nonneg _ _ _) fun i _ => ?_
  rw [wnorm_smul, wnorm_basis]
  have := coord_le (hV.collectedBasis y) w (∑ i, c i • hV.collectedBasis y i) ⟨a, i⟩
  rwa [Basis.repr_sum_self] at this

include hV in
theorem parts (v : W) : ∃ c : ∀ a, V a, v = ∑ a, (c a : W) := by
  have := hV.submodule_iSup_eq_top.ge (Submodule.mem_top (x := v))
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp this
  exact ⟨fun a => ⟨f a, hf.1 a⟩, hf.2.symm.trans (Finsupp.sum_fintype _ _ fun _ => rfl)⟩

/-- A norm is split when the parts of a vector are not larger than the vector. -/
theorem along_iff (β : ∀ a, Basis (Fin (κ a)) K (V a)) (x : Bld K W n) :
    Along hV κ x ↔ ∀ (v : ∀ a, V a) (a : ι), x.val (v a) ≤ x.val (∑ c, (v c : W)) := by
  constructor
  · rintro ⟨y, w, h⟩ v a
    rw [h]
    exact coll_part hV y w v a
  · intro h
    choose y w hy using fun a => (Bld.res (β a) x).2
    refine ⟨y, fun i => w i.1 i.2, funext fun v => ?_⟩
    obtain ⟨b, u, hb⟩ := x.2
    have r (a) (v : V a) : x.val v = wnorm (hV.collectedBasis y) (fun i => w i.1 i.2) v := by
      rw [coll_restrict hV y (fun i => w i.1 i.2) a v]
      exact congrFun (hy a) v
    obtain ⟨c, rfl⟩ := parts hV v
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [hb]
      have := wnorm_sum_le b u univ (fun a => (c a : W)) (wnorm_nonneg (hV.collectedBasis y) (fun i => w i.1 i.2) (∑ a, (c a : W)))
        fun a _ => by
          rw [← hb, r]
          exact coll_part hV y _ c a
      exact this
    · refine wnorm_sum_le _ _ univ (fun a => (c a : W)) (by rw [hb]; exact wnorm_nonneg _ _ _) fun a _ => ?_
      rw [← r]
      exact h c a

theorem res_along (β y : ∀ a, Basis (Fin (κ a)) K (V a)) (w : (Σ a, Fin (κ a)) → ℝ) {x : Bld K W n}
    (h : x.val = wnorm (hV.collectedBasis y) w) (a : ι) : Bld.res (β a) x = Bld.pt (y a) fun i => w ⟨a, i⟩ :=
  Subtype.ext (funext fun v => by
    change x.val v = wnorm (y a) _ v
    rw [h, coll_restrict])

theorem dist_blocks (β : ∀ a, Basis (Fin (κ a)) K (V a)) {x x' : Bld K W n} (h : Along hV κ x) (h' : Along hV κ x') :
    dist x x'^2 = ∑ a, dist (Bld.res (β a) x) (Bld.res (β a) x')^2 := by
  obtain ⟨y, w, w', h, h'⟩ := along_common hV h h'
  rw [dist_index _ h h', Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [res_along hV β y w h, res_along hV β y w' h', Bld.dist_sq]

theorem mid_index [ProperSpace K] {J : Type} [Fintype J] (B : Basis J K W) {x x' : Bld K W n} {s s' : J → ℝ}
    (h : x.val = wnorm B s) (h' : x'.val = wnorm B s') : (mid x x').val = wnorm B fun i => (s i+s' i)/2 := by
  obtain ⟨b, -⟩ := x.2
  let σ : J ≃ Fin n := B.indexEquiv b
  have re (s : J → ℝ) : wnorm B s = wnorm (B.reindex σ) (s ∘ σ.symm) := by
    funext v
    simp only [wnorm, Basis.repr_reindex_apply, Function.comp_apply]
    exact (σ.symm.iSup_comp (g := fun i => ‖B.repr v i‖*Real.exp (s i))).symm
  have e : x = Bld.pt (B.reindex σ) (s ∘ σ.symm) := Subtype.ext (h.trans (re s))
  have e' : x' = Bld.pt (B.reindex σ) (s' ∘ σ.symm) := Subtype.ext (h'.trans (re s'))
  rw [e, e', Bld.mid_pt, re]
  rfl

theorem along_mid [ProperSpace K] : Conv {x : Bld K W n | Along hV κ x} := fun x h x' h' => by
  obtain ⟨y, w, w', h, h'⟩ := along_common hV h h'
  exact ⟨y, _, mid_index _ h h'⟩

theorem res_mid [ProperSpace K] (β : ∀ a, Basis (Fin (κ a)) K (V a)) {x x' : Bld K W n} (h : Along hV κ x)
    (h' : Along hV κ x') (a : ι) : Bld.res (β a) (mid x x') = mid (Bld.res (β a) x) (Bld.res (β a) x') := by
  obtain ⟨y, w, w', h, h'⟩ := along_common hV h h'
  rw [res_along hV β y w h, res_along hV β y w' h', Bld.mid_pt, res_along hV β y _ (mid_index _ h h')]

theorem along_shift (c : ℝ) {x : Bld K W n} (h : Along hV κ (Bld.shift c x)) : Along hV κ x := by
  obtain ⟨y, w, h⟩ := h
  refine ⟨y, fun i => w i+(-c), funext fun v => ?_⟩
  have := congrFun h v
  change Real.exp c*x.val v = _ at this
  unfold wnorm at this ⊢
  have e (i) : ‖(hV.collectedBasis y).repr v i‖*Real.exp (w i+(-c)) = Real.exp (-c)*(‖(hV.collectedBasis y).repr v i‖*Real.exp (w i)) := by
    rw [Real.exp_add]; ring
  simp only [e]
  rw [← Real.mul_iSup_of_nonneg (Real.exp_pos _).le, ← this, ← mul_assoc, ← Real.exp_add]
  simp
end Along

section Unit
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}
  (b₀ : Basis (Fin n) K W)

/-- The multiple of a norm with volume zero. -/
def Bld.unit (x : Bld K W n) : Bld K W n := Bld.shift (-(lvol b₀ x.val/n)) x

theorem lvol_shift (c : ℝ) (x : Bld K W n) : lvol b₀ (Bld.shift c x).val = lvol b₀ x.val+n*c := by
  obtain ⟨b, u, rfl⟩ := Bld.exists_pt x
  rw [Bld.shift_pt]
  change lvol b₀ (wnorm b _) = lvol b₀ (wnorm b u)+_
  rw [lvol_eq, lvol_eq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem lvol_unit [NeZero n] (x : Bld K W n) : lvol b₀ (Bld.unit b₀ x).val = 0 := by
  rw [Bld.unit, lvol_shift]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)]
  ring

theorem lvol_pt (b : Basis (Fin n) K W) (u : Fin n → ℝ) : lvol b₀ (Bld.pt b u).val = ∑ i, u i-Real.log ‖b₀.det b‖ :=
  lvol_eq _ _ _

theorem dist_unit (x y : Bld K W n) :
    dist x y^2 = dist (Bld.unit b₀ x) (Bld.unit b₀ y)^2+(n : ℝ)⁻¹*(lvol b₀ x.val-lvol b₀ y.val)^2 := by
  obtain ⟨b, u, v, rfl, rfl⟩ := Bld.exists_common x y
  rcases Nat.eq_zero_or_pos n with z | n0
  · subst z
    simp [Bld.unit, Bld.shift_pt, Bld.dist_sq]
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0.ne'
  rw [Bld.unit, Bld.unit, Bld.shift_pt, Bld.shift_pt, Bld.dist_sq, Bld.dist_sq, lvol_pt, lvol_pt]
  let D := ∑ i, (v i-u i)
  have hD : ∑ i, v i-∑ i, u i = D := (sum_sub_distrib _ _).symm
  have e (i) : v i+-((∑ i, v i-Real.log ‖b₀.det b‖)/n)-(u i+-((∑ i, u i-Real.log ‖b₀.det b‖)/n)) = (v i-u i)-D/n := by
    rw [← hD]; ring
  have e₂ : ∑ i, u i-Real.log ‖b₀.det b‖-(∑ i, v i-Real.log ‖b₀.det b‖) = -D := by rw [← hD]; ring
  simp only [e, e₂, sub_sq (v _-u _), sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hD]
  field_simp
  ring

theorem unit_le (x y : Bld K W n) : dist (Bld.unit b₀ x) (Bld.unit b₀ y) ≤ dist x y := by
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [dist_unit b₀ x y]
  exact le_add_of_nonneg_right (by positivity)

theorem unit_mid [ProperSpace K] (x y : Bld K W n) :
    Bld.unit b₀ (mid x y) = mid (Bld.unit b₀ x) (Bld.unit b₀ y) := by
  obtain ⟨b, u, v, rfl, rfl⟩ := Bld.exists_common x y
  rw [Bld.mid_pt]
  simp only [Bld.unit, Bld.shift_pt, lvol_pt]
  rw [Bld.mid_pt]
  congr 1
  funext i
  rw [← sum_div, sum_add_distrib]; ring
end Unit

section Classes
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

theorem scale_basis (b : Basis (Fin n) K W) (u : Fin n → ℝ) (c : ℝ) (h : ∀ i, ∃ x : K, x ≠ 0 ∧ Real.log ‖x‖ = u i-c) :
    ∃ b' : Basis (Fin n) K W, Bld.pt b u = Bld.shift c (Bld.pt b' 0) := by
  choose x x0 hx using h
  let b' := b.unitsSMul fun i => (Units.mk0 (x i) (x0 i))⁻¹
  refine ⟨b', ?_⟩
  rw [Bld.shift_pt, Bld.pt_eq]
  funext v
  unfold wnorm
  refine iSup_congr fun i => ?_
  have r : b'.repr v i = x i*b.repr v i := by
    rw [Basis.repr_unitsSMul, inv_inv]; rfl
  have p : 0 < ‖x i‖ := norm_pos_iff.mpr (x0 i)
  simp only [Pi.zero_apply, zero_add]
  rw [r, norm_mul, show u i = Real.log ‖x i‖+c by rw [hx]; ring, Real.exp_add, Real.exp_log p]
  ring

theorem internal_eq {ι : Type} [Fintype ι] [DecidableEq ι] {U V : ι → Submodule K W} (hU : IsInternal U) (hV : IsInternal V)
    (le : ∀ a, U a ≤ V a) : U = V := by
  funext a
  refine le_antisymm (le a) fun v hv => ?_
  obtain ⟨c, hc⟩ := parts hU v
  have ind := (iSupIndep_def.mp hV.submodule_iSupIndep a)
  rw [← add_sum_erase univ (fun a => (c a : W)) (mem_univ a)] at hc
  have m : ∑ d ∈ univ.erase a, (c d : W) ∈ ⨆ d, ⨆ (_ : d ≠ a), V d := Submodule.sum_mem _ fun d hd =>
    Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (ne_of_mem_erase hd) (le d (c d).2))
  have m' : ∑ d ∈ univ.erase a, (c d : W) ∈ V a := by
    rw [show ∑ d ∈ univ.erase a, (c d : W) = v-c a by rw [hc]; abel]
    exact sub_mem hv (le a (c a).2)
  rw [Submodule.disjoint_def.mp ind _ m' m, add_zero] at hc
  rw [hc]; exact (c a).2

/-- Either a norm is a multiple of a vertex or all near norms are split by one direct sum. -/
theorem vertex_or_split [ProperSpace K] [NeZero n] (x : Bld K W n) :
    (∃ (b : Basis (Fin n) K W) (c : ℝ), x = Bld.shift c (Bld.pt b 0)) ∨
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (V : ι → Submodule K W) (hV : IsInternal V) (κ : ι → ℕ)
        (_ : ∀ a, Basis (Fin (κ a)) K (V a)), Nontrivial ι ∧ (∀ a, 0 < κ a) ∧ ∃ ε > 0, ∀ y : Bld K W n, dist y x ≤ ε → Along hV κ y := by
  classical
  obtain ⟨b, u, rfl⟩ := Bld.exists_pt x
  let s : Setoid (Fin n) := ⟨fun i j => ∃ x : K, x ≠ 0 ∧ Real.log ‖x‖ = u i-u j, fun i => ⟨1, one_ne_zero, by simp⟩,
    fun {i j} ⟨x, x0, h⟩ => ⟨x⁻¹, inv_ne_zero x0, by rw [norm_inv, Real.log_inv, h]; ring⟩,
    fun {i j l} ⟨x, x0, h⟩ ⟨y, y0, h'⟩ => ⟨x*y, mul_ne_zero x0 y0, by
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr x0) (norm_ne_zero_iff.mpr y0), h, h']; ring⟩⟩
  by_cases all : ∀ i, s.r i 0
  · left
    obtain ⟨b', h⟩ := scale_basis b u (u 0) all
    exact ⟨b', _, h⟩
  right
  push Not at all
  obtain ⟨i₀, hi₀⟩ := all
  let ι := Quotient s
  let _ : Fintype ι := Fintype.ofFinite ι
  let c (i : Fin n) : ι := Quotient.mk s i
  let z (a : ι) : ℝ := (Fintype.equivFin ι a : ℕ)
  have hz : Function.Injective z := fun a a' h => (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective h))
  have hc (a) : {i | z (c i) = z a} = {i | c i = a} := Set.ext fun i => hz.eq_iff
  let V (a : ι) : Submodule K W := Submodule.span K (b '' {i | c i = a})
  have hV : IsInternal V := by
    have := slopes_internal b (t := fun i => z (c i)) hz fun i => ⟨c i, rfl⟩
    simp only [hc] at this
    exact this
  have : FiniteDimensional K W := b.finiteDimensional_of_finite
  let β (a) : Basis (Fin (finrank K (V a))) K (V a) := finBasis K (V a)
  obtain ⟨ε, ε0, h⟩ := classes b u c fun i j ne x x0 e => ne (Quotient.sound ⟨x, x0, e⟩)
  refine ⟨ι, inferInstance, inferInstance, V, hV, _, β, ⟨c i₀, c 0, fun e => hi₀ (Quotient.exact e)⟩, fun a => ?_, ε, ε0,
    fun y hy => ?_⟩
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep a
    have : Nontrivial (V (c i)) := ⟨⟨b i, Submodule.subset_span ⟨i, rfl, rfl⟩⟩, 0, fun e => b.ne_zero i (congrArg Subtype.val e)⟩
    exact finrank_pos
  · obtain ⟨e, w, hy, he⟩ := h y hy
    choose d hd using he
    have hc' (a) : {i | z (d i) = z a} = {i | d i = a} := Set.ext fun i => hz.eq_iff
    have hU := slopes_internal e (t := fun i => z (d i)) hz fun i => ⟨d i, rfl⟩
    simp only [hc'] at hU
    have eq := internal_eq hU hV fun a => Submodule.span_le.mpr (by
      rintro _ ⟨i, hi, rfl⟩
      have hi : d i = a := hi
      rw [← hi]; exact hd i)
    obtain ⟨σ, y', -, r⟩ := collect hV β e (t := fun i => z (d i)) hz (fun i => ⟨d i, rfl⟩) fun a => by
      rw [hc']; exact (congrFun eq a).symm
    exact ⟨y', _, by rw [hy, r]⟩
end Classes

section Nested
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

theorem lvol_map {J : Type} [Fintype J] [DecidableEq J] {F G : Type} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : F ≃ₗ[K] G) (β : Basis J K F) (N : G → ℝ) (h : ∃ (b : Basis J K G) (u : J → ℝ), N = wnorm b u) :
    lvol (β.map f) N = lvol β fun v => N (f v) := by
  obtain ⟨b, u, rfl⟩ := h
  have e : (fun v => wnorm b u (f v)) = wnorm (b.map f.symm) u := by
    funext v
    simp only [wnorm, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [e, lvol_eq, lvol_eq, Basis.det_map]
  congr 3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ}
  (β : ∀ a, Basis (Fin (κ a)) K (V a)) {J : ι → Type} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
  {U : ∀ a, J a → Submodule K (V a)} (hU : ∀ a, IsInternal (U a)) {m : ∀ a, J a → ℕ}
  (γ : ∀ a b, Basis (Fin (m a b)) K (U a b))

include hU γ in
theorem nested_part (x : Bld K W n) (hx : Along hV κ x) (hr : ∀ a, Along (hU a) (m a) (Bld.res (β a) x))
    (v : ∀ a b, U a b) (a : ι) (b : J a) :
    x.val ((v a b : V a) : W) ≤ x.val (∑ a, ∑ b, ((v a b : V a) : W)) := by
  have h₁ : (Bld.res (β a) x).val (v a b) ≤ (Bld.res (β a) x).val (∑ b, (v a b : V a)) :=
    (along_iff (hU a) (γ a) _).mp (hr a) (v a) b
  let s (a : ι) : V a := ∑ b, (v a b : V a)
  have h₂ : x.val (s a) ≤ x.val (∑ a, (s a : W)) := (along_iff hV β x).mp hx s a
  have e (a) : (s a : W) = ∑ b, ((v a b : V a) : W) := AddSubmonoidClass.coe_finsetSum _ _
  have h₁ : x.val ((v a b : V a) : W) ≤ x.val (s a) := h₁
  simp only [e] at h₁ h₂
  exact h₁.trans h₂

/-- A part of a part. -/
def Part (U : ∀ a, J a → Submodule K (V a)) (p : Σ a, J a) : Submodule K W := (U p.1 p.2).map (V p.1).subtype

def partEquiv (U : ∀ a, J a → Submodule K (V a)) (p : Σ a, J a) : U p.1 p.2 ≃ₗ[K] Part U p :=
  Submodule.equivMapOfInjective _ (V p.1).injective_subtype _

theorem part_coe (p : Σ a, J a) (v : U p.1 p.2) : ((partEquiv U p v : Part U p) : W) = ((v : V p.1) : W) :=
  Submodule.coe_equivMapOfInjective_apply _ _ _ _

theorem coll_apply {ι : Type} [DecidableEq ι] {W : Type} [AddCommGroup W] [Module K W] {V : ι → Submodule K W} (hV : IsInternal V)
    {α : ι → Type} (v : ∀ a, Basis (α a) K (V a)) (a : ι) (i : α a) : hV.collectedBasis v ⟨a, i⟩ = v a i := by
  rw [hV.collectedBasis_coe]

include hV hU γ in
theorem part_frame : ∃ B : Basis (Σ p : (Σ a, J a), Fin (m p.1 p.2)) K W, ∀ p i, B ⟨p, i⟩ = ((γ p.1 p.2 i : V p.1) : W) := by
  refine ⟨(hV.collectedBasis fun a => (hU a).collectedBasis (γ a)).reindex (Equiv.sigmaAssoc fun a b => Fin (m a b)).symm,
    fun p i => ?_⟩
  rw [Basis.reindex_apply]
  refine (coll_apply hV (fun a => (hU a).collectedBasis (γ a)) p.1 ⟨p.2, i⟩).trans ?_
  exact congrArg Subtype.val (coll_apply (hU p.1) (γ p.1) p.2 i)

include hV hU γ in
theorem part_internal : IsInternal (Part U) := by
  obtain ⟨B, hB⟩ := part_frame hV hU γ
  have eT : Part U = fun p => Submodule.span K (Set.range fun i : Fin (m p.1 p.2) => B ⟨p, i⟩) := by
    funext p
    have : (fun i : Fin (m p.1 p.2) => B ⟨p, i⟩) = (V p.1).subtype ∘ (U p.1 p.2).subtype ∘ γ p.1 p.2 := funext (hB p)
    rw [this, Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span, (γ p.1 p.2).span_eq,
      Submodule.map_top, Submodule.range_subtype]
    rfl
  rw [eT]; exact span_internal B

/-- The bases of the parts. -/
def partBasis (p : Σ a, J a) : Basis (Fin (m p.1 p.2)) K (Part U p) := (γ p.1 p.2).map (partEquiv U p)

include β γ in
theorem part_along (hT : IsInternal (Part U)) {x : Bld K W n} (hx : Along hV κ x)
    (hr : ∀ a, Along (hU a) (m a) (Bld.res (β a) x)) : Along hT (fun p => m p.1 p.2) x := by
  refine (along_iff hT (partBasis γ) x).mpr fun v p => ?_
  let v' (a : ι) (b : J a) : U a b := (partEquiv U ⟨a, b⟩).symm (v ⟨a, b⟩)
  have ev (a) (b : J a) : ((v' a b : V a) : W) = v ⟨a, b⟩ :=
    (part_coe ⟨a, b⟩ (v' a b)).symm.trans (congrArg Subtype.val ((partEquiv U ⟨a, b⟩).apply_symm_apply (v ⟨a, b⟩)))
  have h := nested_part hV β hU γ x hx hr v' p.1 p.2
  simp only [ev] at h
  rw [Fintype.sum_sigma]
  exact h

theorem part_vol (x : Bld K W n) (p : Σ a, J a) :
    bvol (partBasis γ) x.val p = bvol (γ p.1) (Bld.res (β p.1) x).val p.2 := by
  refine (lvol_map (partEquiv U p) (γ p.1 p.2) (fun v => x.val v) (Bld.res (partBasis γ p) x).2).trans ?_
  simp only [part_coe]
  rfl
end Nested
end HarmonicMaps
