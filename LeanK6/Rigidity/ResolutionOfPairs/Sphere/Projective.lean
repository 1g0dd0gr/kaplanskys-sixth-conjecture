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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Projective coordinates for the compact closure in §4.6

Send a complex line to its Hermitian projector, viewed in the product of the
coordinate spaces. The image is compact by normalization on the unit sphere.
The affine chart is closed in the open set where the first diagonal entry is
nonzero. This constructs a topological compactification for a closed embedding
into affine space, without any smoothness hypothesis or conclusion.
-/

noncomputable section

open Topology

namespace LeanK6.ProjectiveChart

variable {I : Type*}

section Projection

variable [Fintype I]

/-- The denominator is a sum of real squares with at least one positive term. -/
theorem sum_mul_star_ne_zero (v : I → ℂ) (hv : v ≠ 0) :
    (∑ k, v k * star (v k)) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ i, Complex.normSq (v i) :=
    Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_sum] using
    (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- The Hermitian projector of a nonzero vector, in matrix coordinates. -/
def pi : C({v : I → ℂ // v ≠ 0}, I → I → ℂ) where
  toFun v i j := v.val i * star (v.val j) / (∑ k, v.val k * star (v.val k))
  continuous_toFun := by
    have hc (i : I) : Continuous fun v : {v : I → ℂ // v ≠ 0} ↦ v.val i :=
      (continuous_apply i).comp continuous_subtypeVal
    have hd : Continuous fun v : {v : I → ℂ // v ≠ 0} ↦
        ∑ k, v.val k * star (v.val k) :=
      continuous_finsetSum _ fun k _ ↦ (hc k).mul (hc k).star
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((hc i).mul (hc j).star).div₀ hd fun v ↦ sum_mul_star_ne_zero v.val v.property

theorem pi_apply (v : {v : I → ℂ // v ≠ 0}) (i j : I) :
    pi v i j = v.val i * star (v.val j) / (∑ k, v.val k * star (v.val k)) := rfl

/-- Both numerator and denominator scale by the same nonzero factor. -/
theorem pi_smul (v : I → ℂ) (hv : v ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    pi ⟨a • v, smul_ne_zero ha hv⟩ = pi ⟨v, hv⟩ := by
  have hmul (x y : ℂ) : a * x * star (a * y) = a * star a * (x * star y) := by
    rw [star_mul, mul_comm (star y), mul_mul_mul_comm]
  funext i j
  simp only [pi_apply, Pi.smul_apply, smul_eq_mul, hmul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_ne_zero ha (star_ne_zero.mpr ha))

/-- Self-adjointness in coordinates. -/
theorem pi_hermitian (v : {v : I → ℂ // v ≠ 0}) (i j : I) :
    star (pi v i j) = pi v j i := by
  simp only [pi_apply, star_div₀, star_sum, star_mul, star_star]

/-- Matrix multiplication by the projector takes values in the line through `v`. -/
theorem pi_mulVec (v : {v : I → ℂ // v ≠ 0}) (x : I → ℂ) :
    (fun i ↦ ∑ j, pi v i j * x j) =
      ((∑ j, star (v.val j) * x j) / (∑ j, v.val j * star (v.val j))) • v.val := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm _ (v.val i), ← mul_div_assoc,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [pi_apply, div_mul_eq_mul_div, mul_assoc]

/-- The nonzero vector spanning that line is fixed. -/
theorem pi_mulVec_self (v : {v : I → ℂ // v ≠ 0}) :
    (fun i ↦ ∑ j, pi v i j * v.val j) = v.val := by
  have he : (∑ j, star (v.val j) * v.val j) = ∑ j, v.val j * star (v.val j) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [pi_mulVec, he, div_self (sum_mul_star_ne_zero _ v.property), one_smul]

theorem pi_idempotent (v : {v : I → ℂ // v ≠ 0}) (i j : I) :
    (∑ k, pi v i k * pi v k j) = pi v i j := by
  calc
    _ = (∑ k, pi v i k * v.val k) * star (v.val j) / (∑ k, v.val k * star (v.val k)) := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [pi_apply v k j, ← mul_div_assoc, ← mul_assoc]
    _ = pi v i j := by
      rw [show (∑ k, pi v i k * v.val k) = v.val i from congrFun (pi_mulVec_self v) i]
      rfl

/-- The fibers are precisely the nonzero scalar orbits. -/
theorem pi_eq_iff (u v : {v : I → ℂ // v ≠ 0}) :
    pi u = pi v ↔ ∃ a : ℂ, a ≠ 0 ∧ u.val = a • v.val := by
  constructor
  · intro h
    have hx := pi_mulVec_self u
    rw [h, pi_mulVec] at hx
    refine ⟨_, ?_, hx.symm⟩
    intro ha
    rw [ha, zero_smul] at hx
    exact u.property hx.symm
  · rintro ⟨a, ha, he⟩
    calc
      pi u = pi ⟨a • v.val, smul_ne_zero ha v.property⟩ := congrArg pi (Subtype.ext he)
      _ = pi v := pi_smul _ _ a ha

/-- Every line has a unit representative for the sup norm on the finite product. -/
theorem isCompact_range_pi : IsCompact (Set.range (pi (I := I))) := by
  let p : Metric.sphere (0 : I → ℂ) 1 → {v : I → ℂ // v ≠ 0} :=
    fun u ↦ ⟨u.val, ne_zero_of_mem_unit_sphere u⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  have he : Set.range (pi ∘ p) = Set.range (pi (I := I)) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨p u, rfl⟩
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      let a : ℂ := (‖v‖ : ℂ)⁻¹
      have hn := norm_ne_zero_iff.mpr hv
      have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
      have hu : a • v ∈ Metric.sphere (0 : I → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul]
        unfold a
        rw [norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
      exact ⟨⟨a • v, hu⟩, pi_smul v hv a ha⟩
  rw [← he]
  exact isCompact_range (pi.continuous.comp hp)

end Projection

/-- Prepend the homogeneous coordinate 1. -/
def homogenize (x : I → ℂ) (i : Option I) : ℂ := i.elim 1 x

theorem homogenize_ne_zero (x : I → ℂ) : homogenize x ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h none)

/-- The open subset of the ambient matrix space supporting the ratio map. -/
def chart (I : Type*) : Set (Option I → Option I → ℂ) := {M | M none none ≠ 0}

theorem isOpen_chart (I : Type*) : IsOpen (chart I) :=
  isOpen_ne.preimage (continuous_apply_apply (ρ := fun _ _ : Option I ↦ ℂ) none none)

/-- Reconstruction is continuous on the entire open chart. -/
def ratio : C(chart I, I → ℂ) where
  toFun M i := M.val (some i) none / M.val none none
  continuous_toFun := by
    have hc (i : Option I) : Continuous fun M : chart I ↦ M.val i none :=
      (continuous_apply_apply i none).comp continuous_subtypeVal
    exact continuous_pi fun i ↦ (hc (some i)).div₀ (hc none) fun M ↦ M.property

theorem ratio_apply (M : chart I) (i : I) :
    ratio M i = M.val (some i) none / M.val none none := rfl

variable [Fintype I]

/-- The affine inclusion in matrix coordinates. -/
def affine : C((I → ℂ), Option I → Option I → ℂ) where
  toFun x := pi ⟨homogenize x, homogenize_ne_zero x⟩
  continuous_toFun := by
    have hc : Continuous (homogenize (I := I)) := by
      apply continuous_pi
      rintro (_ | i)
      · exact continuous_const
      · exact continuous_apply i
    exact pi.continuous.comp (hc.subtype_mk homogenize_ne_zero)

theorem affine_apply (x : I → ℂ) :
    affine x = pi ⟨homogenize x, homogenize_ne_zero x⟩ := rfl

theorem affine_none_none_ne_zero (x : I → ℂ) : affine x none none ≠ 0 := by
  rw [affine_apply, pi_apply]
  exact div_ne_zero (mul_ne_zero one_ne_zero (star_ne_zero.mpr one_ne_zero))
    (sum_mul_star_ne_zero _ (homogenize_ne_zero x))

theorem affine_ratio (x : I → ℂ) (i : I) :
    affine x (some i) none / affine x none none = x i := by
  rw [affine_apply, pi_apply, pi_apply,
    div_div_div_cancel_right₀ (sum_mul_star_ne_zero _ (homogenize_ne_zero x))]
  change x i * star (1 : ℂ) / (1 * star (1 : ℂ)) = x i
  rw [star_one, mul_one, mul_one, div_one]

/-- The affine map with codomain restricted to the open chart. -/
def affineChart : C((I → ℂ), chart I) where
  toFun x := ⟨affine x, affine_none_none_ne_zero x⟩
  continuous_toFun := affine.continuous.subtype_mk _

@[simp] theorem ratio_affineChart (x : I → ℂ) : ratio (affineChart x) = x :=
  funext (affine_ratio x)

/-- A continuous left inverse gives a closed embedding into the Hausdorff chart. -/
theorem isClosedEmbedding_affineChart : IsClosedEmbedding (affineChart (I := I)) :=
  Function.LeftInverse.isClosedEmbedding (f := ratio) (g := affineChart)
    ratio_affineChart ratio.continuous affineChart.continuous

theorem isEmbedding_affine : IsEmbedding (affine (I := I)) :=
  IsEmbedding.subtypeVal.comp (isClosedEmbedding_affineChart (I := I)).isEmbedding

variable {X : Type*} [TopologicalSpace X]

/-- The projective closure of the given affine image. -/
def Z (f : C(X, I → ℂ)) : Set (Option I → Option I → ℂ) :=
  closure (Set.range (affine.comp f))

theorem Z_subset_range_pi (f : C(X, I → ℂ)) :
    Z f ⊆ Set.range (pi (I := Option I)) := by
  refine closure_minimal ?_ isCompact_range_pi.isClosed
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨homogenize (f x), homogenize_ne_zero (f x)⟩, rfl⟩

theorem isCompact_Z (f : C(X, I → ℂ)) : IsCompact (Z f) :=
  isCompact_range_pi.of_isClosed_subset isClosed_closure (Z_subset_range_pi f)

instance compactSpace_Z (f : C(X, I → ℂ)) : CompactSpace (Z f) :=
  isCompact_iff_compactSpace.mp (isCompact_Z f)

/-- The original space mapped into its projective closure. -/
def toZ (f : C(X, I → ℂ)) : C(X, Z f) where
  toFun x := ⟨affine (f x), subset_closure ⟨x, rfl⟩⟩
  continuous_toFun := (affine.comp f).continuous.subtype_mk _

@[simp] theorem toZ_apply (f : C(X, I → ℂ)) (x : X) :
    (toZ f x).val = affine (f x) := rfl

theorem denseRange_toZ (f : C(X, I → ℂ)) : DenseRange (toZ f) := by
  intro z
  rw [closure_subtype, ← Set.range_comp]
  exact z.property

/-- In the open chart the original image is already closed, so the
projective closure adds points only where the first diagonal entry vanishes. -/
theorem range_toZ {f : C(X, I → ℂ)} (hf : IsClosedEmbedding f) :
    Set.range (toZ f) = {z : Z f | z.val none none ≠ 0} := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact affine_none_none_ne_zero (f x)
  · intro hz
    let u : chart I := ⟨z.val, hz⟩
    have hu : u ∈ closure (Set.range (affineChart ∘ f)) := by
      rw [closure_subtype, ← Set.range_comp]
      exact z.property
    obtain ⟨x, hx⟩ := (isClosedEmbedding_affineChart.comp hf).isClosed_range.closure_subset hu
    exact ⟨x, Subtype.ext (congrArg (fun M : chart I ↦ M.val) hx)⟩

theorem isOpenEmbedding_toZ {f : C(X, I → ℂ)} (hf : IsClosedEmbedding f) :
    IsOpenEmbedding (toZ f) := by
  constructor
  · exact (isEmbedding_affine.comp hf.isEmbedding).codRestrict (Z f)
      (fun x ↦ (toZ f x).property)
  · rw [range_toZ hf]
    exact (isOpen_chart I).preimage continuous_subtypeVal

end LeanK6.ProjectiveChart
end

/-!
# Projective slices at an arbitrary pivot (§4.6)

For a nonzero diagonal entry, divide its entire column by that entry. This
retains the pivot coordinate, normalized to one. The slice of a closed
projective set is closed in the full vector space, and its projection is an
open embedding into the original set.
-/

noncomputable section

namespace LeanK6.ProjectiveChart

variable {I : Type*}

/-- Read the column at `k`, normalized by its diagonal entry. -/
def patchRead (k : I) (M : I → I → ℂ) : I → ℂ := fun i ↦ M i k / M k k

theorem patchRead_cont (k : I) {M : I → I → ℂ} (h : M k k ≠ 0) :
    ContinuousAt (patchRead k) M := by
  have hc (i : I) : ContinuousAt (fun N : I → I → ℂ ↦ N i k) M :=
    (continuous_apply_apply i k).continuousAt
  exact continuousAt_pi.mpr fun i ↦ (hc i).div₀ (hc k) h

theorem patchRead_pivot (k : I) {M : I → I → ℂ} (h : M k k ≠ 0) :
    patchRead k M k = 1 := div_self h

private theorem ne_zero_of_pivot_one {k : I} {x : I → ℂ} (h : x k = 1) : x ≠ 0 :=
  fun he ↦ one_ne_zero (h.symm.trans (congrFun he k))

/-- The relatively open domain of a pivot inside a set of projectors. -/
def patchDomain (k : I) (S : Set (I → I → ℂ)) : Set S :=
  {M : S | M.val k k ≠ 0}

theorem isOpen_patchDomain (k : I) (S : Set (I → I → ℂ)) :
    IsOpen (patchDomain k S) := by
  have hc : Continuous fun M : S ↦ M.val k k :=
    (continuous_apply_apply k k).comp continuous_subtypeVal
  exact isOpen_ne.preimage hc

/-- The normalized coordinates in the full vector space, retaining slot `k`. -/
def patchImage (k : I) (S : Set (I → I → ℂ)) : Set (I → ℂ) :=
  {x | ∃ M ∈ S, M k k ≠ 0 ∧ patchRead k M = x}

variable {S : Set (I → I → ℂ)}

theorem patchImage_pivot (k : I) {x : I → ℂ} (hx : x ∈ patchImage k S) :
    x k = 1 := by
  obtain ⟨M, _, h, rfl⟩ := hx
  exact patchRead_pivot k h

theorem patchImage_ne_zero (k : I) {x : I → ℂ} (hx : x ∈ patchImage k S) :
    x ≠ 0 := ne_zero_of_pivot_one (patchImage_pivot k hx)

variable [Fintype I]

theorem patchRead_pi (k : I) (v : {v : I → ℂ // v ≠ 0}) (h : v.val k ≠ 0) :
    patchRead k (pi v) = fun i ↦ v.val i / v.val k := by
  funext i
  unfold patchRead
  rw [pi_apply, pi_apply, div_div_div_cancel_right₀ (sum_mul_star_ne_zero _ v.property),
    mul_div_mul_right _ _ (star_ne_zero.mpr h)]

theorem pi_pivot_ne (k : I) (v : {v : I → ℂ // v ≠ 0}) (h : v.val k ≠ 0) :
    pi v k k ≠ 0 := by
  rw [pi_apply]
  exact div_ne_zero (mul_ne_zero h (star_ne_zero.mpr h)) (sum_mul_star_ne_zero _ v.property)

theorem pi_pivot_ne_iff (k : I) (v : {v : I → ℂ // v ≠ 0}) :
    pi v k k ≠ 0 ↔ v.val k ≠ 0 := by
  refine ⟨fun h he ↦ h ?_, pi_pivot_ne k v⟩
  rw [pi_apply, he, zero_mul, zero_div]

theorem patchRead_pi_of_one (k : I) (v : {v : I → ℂ // v ≠ 0}) (h : v.val k = 1) :
    patchRead k (pi v) = v.val := by
  rw [patchRead_pi k v (by rw [h]; exact one_ne_zero)]
  simp only [h, div_one]

/-- Reconstruct an arbitrary projector from its normalized column. -/
theorem pi_patchRead (k : I) {M : I → I → ℂ}
    (m : M ∈ Set.range (pi (I := I))) (h : M k k ≠ 0) :
    ∃ nz : patchRead k M ≠ 0, pi ⟨patchRead k M, nz⟩ = M := by
  obtain ⟨v, rfl⟩ := m
  have hv := (pi_pivot_ne_iff k v).mp h
  refine ⟨ne_zero_of_pivot_one (patchRead_pivot k h),
    (pi_eq_iff _ _).mpr ⟨(v.val k)⁻¹, inv_ne_zero hv, ?_⟩⟩
  change patchRead k (pi v) = (v.val k)⁻¹ • v.val
  rw [patchRead_pi k v hv]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem exists_pivot {M : I → I → ℂ} (m : M ∈ Set.range (pi (I := I))) :
    ∃ k : I, M k k ≠ 0 := by
  obtain ⟨v, rfl⟩ := m
  obtain ⟨k, hk⟩ := Function.ne_iff.mp v.property
  exact ⟨k, pi_pivot_ne k v hk⟩

theorem iUnion_patchDomain (hs : S ⊆ Set.range (pi (I := I))) :
    (⋃ k : I, patchDomain k S) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro M
  obtain ⟨k, hk⟩ := exists_pivot (hs M.property)
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-- A normalized vector belongs to the slice exactly when it projects into `S`. -/
theorem mem_patchImage_iff (k : I) (hs : S ⊆ Set.range (pi (I := I))) {x : I → ℂ} :
    x ∈ patchImage k S ↔ x k = 1 ∧ ∃ nz : x ≠ 0, pi ⟨x, nz⟩ ∈ S := by
  constructor
  · rintro ⟨M, hM, h, rfl⟩
    obtain ⟨nz, he⟩ := pi_patchRead k (hs hM) h
    exact ⟨patchRead_pivot k h, nz, he.symm ▸ hM⟩
  · rintro ⟨hx, nz, hm⟩
    have hk : x k ≠ 0 := by rw [hx]; exact one_ne_zero
    exact ⟨pi ⟨x, nz⟩, hm, pi_pivot_ne k ⟨x, nz⟩ hk, patchRead_pi_of_one k ⟨x, nz⟩ hx⟩

/-- Pull back the closed set along the continuous projection on the affine
hyperplane `x k = 1`, then use that the hyperplane itself is closed. -/
theorem patch_closed (k : I) (hS : IsClosed S) (hs : S ⊆ Set.range (pi (I := I))) :
    IsClosed {x : I → ℂ | ∃ M ∈ S, M k k ≠ 0 ∧ patchRead k M = x} := by
  change IsClosed (patchImage k S)
  let T : Set (I → ℂ) := {x | x k = 1}
  have hT : IsClosed T := isClosed_eq (continuous_apply k) continuous_const
  let g : T → {v : I → ℂ // v ≠ 0} :=
    fun x ↦ ⟨x.val, ne_zero_of_pivot_one (k := k) x.property⟩
  have hg : Continuous g := continuous_subtypeVal.subtype_mk _
  have he : patchImage k S = (Subtype.val : T → I → ℂ) '' ((pi ∘ g) ⁻¹' S) := by
    apply Set.ext
    intro x
    rw [mem_patchImage_iff k hs]
    constructor
    · rintro ⟨hx, _, hm⟩
      exact ⟨⟨x, hx⟩, hm, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, (g u).property, hu⟩
  rw [he]
  exact hT.isClosedMap_subtypeVal _ (hS.preimage (pi.continuous.comp hg))

/-- Relative closedness in the space of projectors suffices, since that
space is compact in the Hausdorff matrix space. -/
theorem patch_closed_relative (k : I)
    (hS : IsClosed {M : Set.range (pi (I := I)) | M.val ∈ S})
    (hs : S ⊆ Set.range (pi (I := I))) : IsClosed (patchImage k S) := by
  have hc := (isCompact_range_pi (I := I)).isClosed.isClosedEmbedding_subtypeVal
  refine patch_closed k ?_ hs
  exact (hc.isClosed_iff_preimage_isClosed (s := S) (by rw [Subtype.range_coe]; exact hs)).mpr hS

/-- Projection of a normalized vector back to the original set. -/
def patchProject (k : I) (hs : S ⊆ Set.range (pi (I := I))) :
    C(patchImage k S, S) where
  toFun x := ⟨pi ⟨x.val, patchImage_ne_zero k x.property⟩,
    ((mem_patchImage_iff k hs).mp x.property).2.choose_spec⟩
  continuous_toFun := by
    have hc : Continuous fun x : patchImage k S ↦
        (⟨x.val, patchImage_ne_zero k x.property⟩ : {v : I → ℂ // v ≠ 0}) :=
      continuous_subtypeVal.subtype_mk _
    exact (pi.continuous.comp hc).subtype_mk _

theorem patchProject_apply (k : I) (hs : S ⊆ Set.range (pi (I := I))) (x : patchImage k S) :
    (patchProject k hs x).val = pi ⟨x.val, patchImage_ne_zero k x.property⟩ := rfl

theorem patchProject_mem (k : I) (hs : S ⊆ Set.range (pi (I := I))) (x : patchImage k S) :
    patchProject k hs x ∈ patchDomain k S := by
  have hk : x.val k ≠ 0 := by rw [patchImage_pivot k x.property]; exact one_ne_zero
  exact pi_pivot_ne k ⟨x.val, patchImage_ne_zero k x.property⟩ hk

/-- Reading a column and projecting a normalized vector are mutual continuous
inverses. This equivalence holds for any subset of the projector image. -/
def patchHomeomorph (k : I) (hs : S ⊆ Set.range (pi (I := I))) :
    patchDomain k S ≃ₜ patchImage k S where
  toFun M := ⟨patchRead k M.val.val, M.val.val, M.val.property, M.property, rfl⟩
  invFun x := ⟨patchProject k hs x, patchProject_mem k hs x⟩
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    exact (pi_patchRead k (hs M.val.property) M.property).choose_spec
  right_inv x := by
    apply Subtype.ext
    exact patchRead_pi_of_one k ⟨x.val, patchImage_ne_zero k x.property⟩
      (patchImage_pivot k x.property)
  continuous_toFun := by
    have hv : Continuous fun M : patchDomain k S ↦ M.val.val :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hc : Continuous fun M : patchDomain k S ↦ patchRead k M.val.val :=
      continuous_iff_continuousAt.mpr fun M ↦
        (patchRead_cont k (M := M.val.val) M.property).comp
          (f := fun u : patchDomain k S ↦ u.val.val) (x := M) hv.continuousAt
    exact hc.subtype_mk _
  continuous_invFun := (patchProject k hs).continuous.subtype_mk _

@[simp] theorem patchHomeomorph_apply (k : I) (hs : S ⊆ Set.range (pi (I := I)))
    (M : patchDomain k S) :
    (patchHomeomorph k hs M).val = patchRead k M.val.val := rfl

@[simp] theorem patchHomeomorph_symm_apply (k : I) (hs : S ⊆ Set.range (pi (I := I)))
    (x : patchImage k S) :
    ((patchHomeomorph k hs).symm x).val = patchProject k hs x := rfl

theorem isOpenEmbedding_patchProject (k : I) (hs : S ⊆ Set.range (pi (I := I))) :
    Topology.IsOpenEmbedding (patchProject k hs) :=
  (isOpen_patchDomain k S).isOpenEmbedding_subtypeVal.comp
    (patchHomeomorph k hs).symm.isOpenEmbedding

theorem range_patchProject (k : I) (hs : S ⊆ Set.range (pi (I := I))) :
    Set.range (patchProject k hs) = patchDomain k S := by
  apply Set.ext
  intro M
  constructor
  · rintro ⟨x, rfl⟩
    exact patchProject_mem k hs x
  · intro h
    exact ⟨patchHomeomorph k hs ⟨M, h⟩, congrArg (fun u : patchDomain k S ↦ u.val)
      ((patchHomeomorph k hs).symm_apply_apply ⟨M, h⟩)⟩

end LeanK6.ProjectiveChart
end

noncomputable section
namespace LeanK6.ProjectiveChart
open Set Topology
open scoped BigOperators Classical

variable {X I J K : Type*} [TopologicalSpace X]

def segreVector (u : {u : I → ℂ // u ≠ 0}) (v : {v : J → ℂ // v ≠ 0}) :
    {w : I × J → ℂ // w ≠ 0} :=
  ⟨fun s => u.val s.1 * v.val s.2, by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp u.property
    obtain ⟨j,hj⟩ := Function.ne_iff.mp v.property
    intro e
    exact (mul_ne_zero hi hj) (congrFun e (i,j))⟩

def segre (a : C(X,{u : I → ℂ // u ≠ 0})) (b : C(X,{v : J → ℂ // v ≠ 0})) :
    C(X,{w : I × J → ℂ // w ≠ 0}) :=
  ⟨fun x => segreVector (a x) (b x),
    (continuous_pi fun (s : I × J) =>
      ((continuous_apply s.1).comp a.continuous.subtypeVal).mul
        ((continuous_apply s.2).comp b.continuous.subtypeVal)).subtype_mk _⟩

@[simp] theorem segre_apply (a : C(X,{u : I → ℂ // u ≠ 0}))
    (b : C(X,{v : J → ℂ // v ≠ 0})) (x : X) (s : I × J) :
    (segre a b x).val s = (a x).val s.1 * (b x).val s.2 := rfl

variable [Fintype I] [Fintype J]

theorem pi_segreVector (u : {u : I → ℂ // u ≠ 0}) (v : {v : J → ℂ // v ≠ 0})
    (s r : I × J) :
    pi (segreVector u v) s r = pi u s.1 r.1 * pi v s.2 r.2 := by
  have mul_star (a b c d : ℂ) : a*b*star (c*d) = (a*star c)*(b*star d) := by
    rw [star_mul]
    ring
  have E :
      (∑ k : I × J, (segreVector u v).val k * star ((segreVector u v).val k)) =
        (∑ i : I, u.val i * star (u.val i)) * (∑ j : J, v.val j * star (v.val j)) := by
    simp only [segreVector,Fintype.sum_prod_type,mul_star,← Finset.mul_sum,← Finset.sum_mul]
  rw [pi_apply,pi_apply,pi_apply,E,div_mul_div_comm]
  simp only [segreVector,mul_star]

theorem pi_segre (a : C(X,{u : I → ℂ // u ≠ 0}))
    (b : C(X,{v : J → ℂ // v ≠ 0})) (x : X) (s r : I × J) :
    pi (segre a b x) s r = pi (a x) s.1 r.1 * pi (b x) s.2 r.2 :=
  pi_segreVector (a x) (b x) s r

theorem pi_trace (v : {v : J → ℂ // v ≠ 0}) : (∑ j, pi v j j) = 1 := by
  simp only [pi_apply,← Finset.sum_div]
  exact div_self (sum_mul_star_ne_zero _ v.property)

def partialTraceLeft (I J : Type*) [Fintype J] :
    C((I × J → I × J → ℂ), I → I → ℂ) :=
  ⟨fun M i r => ∑ j, M (i,j) (r,j),
    continuous_pi fun i => continuous_pi fun r =>
      continuous_finsetSum _ fun j _ =>
        (continuous_apply (r,j)).comp (continuous_apply (i,j))⟩

theorem partialTraceLeft_segre (a : C(X,{u : I → ℂ // u ≠ 0}))
    (b : C(X,{v : J → ℂ // v ≠ 0})) (x : X) :
    partialTraceLeft I J (pi (segre a b x)) = pi (a x) := by
  funext i r
  change (∑ j, pi (segre a b x) (i,j) (r,j)) = _
  simp only [pi_segre,← Finset.mul_sum,pi_trace,mul_one]

variable [Fintype K]

def projectiveClosure (c : C(X,{w : K → ℂ // w ≠ 0})) : Set (K → K → ℂ) :=
  closure (Set.range (pi.comp c))

def projectiveEntry (c : C(X,{w : K → ℂ // w ≠ 0})) : C(X,projectiveClosure c) :=
  ⟨fun x => ⟨pi (c x), subset_closure ⟨x,rfl⟩⟩,
    (pi.continuous.comp c.continuous).subtype_mk _⟩

@[simp] theorem projectiveEntry_val (c : C(X,{w : K → ℂ // w ≠ 0})) (x : X) :
    (projectiveEntry c x).val = pi (c x) := rfl

theorem compact_projectiveClosure (c : C(X,{w : K → ℂ // w ≠ 0})) :
    IsCompact (projectiveClosure c) :=
  isCompact_range_pi.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨x,e⟩ => ⟨c x,e⟩) isCompact_range_pi.isClosed)

instance (c : C(X,{w : K → ℂ // w ≠ 0})) : CompactSpace (projectiveClosure c) :=
  isCompact_iff_compactSpace.mp (compact_projectiveClosure c)

theorem dense_projectiveEntry (c : C(X,{w : K → ℂ // w ≠ 0})) :
    DenseRange (projectiveEntry c) := by
  intro z
  rw [closure_subtype,← Set.range_comp]
  exact z.property

variable (a : C(X,{u : I → ℂ // u ≠ 0})) (b : C(X,{v : J → ℂ // v ≠ 0}))

def segreLeft : C(projectiveClosure (segre a b),projectiveClosure a) := by
  have sub : projectiveClosure (segre a b) ⊆ (partialTraceLeft I J) ⁻¹' projectiveClosure a := by
    refine closure_minimal ?_ (isClosed_closure.preimage (partialTraceLeft I J).continuous)
    rintro _ ⟨x,rfl⟩
    change partialTraceLeft I J (pi (segre a b x)) ∈ projectiveClosure a
    rw [partialTraceLeft_segre]
    exact (projectiveEntry a x).property
  exact ⟨fun z => ⟨partialTraceLeft I J z.val,sub z.property⟩,
    ((partialTraceLeft I J).continuous.comp continuous_subtypeVal).subtype_mk _⟩

@[simp] theorem segreLeft_entry (x : X) :
    segreLeft a b (projectiveEntry (segre a b) x) = projectiveEntry a x :=
  Subtype.ext (partialTraceLeft_segre a b x)

theorem projectiveEntry_isEmbedding {c : C(X,{w : K → ℂ // w ≠ 0})}
    (h : IsEmbedding (pi.comp c)) : IsEmbedding (projectiveEntry c) :=
  h.codRestrict _ fun x => (projectiveEntry c x).property

theorem segreEntry_range (h : IsEmbedding (pi.comp a)) :
    Set.range (projectiveEntry (segre a b)) =
      (segreLeft a b) ⁻¹' Set.range (projectiveEntry a) := by
  let c := projectiveEntry (segre a b)
  let d := projectiveEntry a
  let l := segreLeft a b
  let U := l ⁻¹' Set.range d
  have H : ∀ x, c x ∈ U := fun x => ⟨x,(segreLeft_entry a b x).symm⟩
  let C : C(X,U) := ⟨fun x => ⟨c x,H x⟩,c.continuous.subtype_mk _⟩
  let r : U → X := fun z => Classical.choose z.property
  have R (z : U) : d (r z) = l z.val := Classical.choose_spec z.property
  have dEmb : IsEmbedding d := projectiveEntry_isEmbedding h
  have contR : Continuous r := dEmb.isInducing.continuous_iff.mpr
    (show Continuous (d ∘ r) from by
      rw [show d ∘ r = l ∘ Subtype.val from funext R]
      exact l.continuous.comp continuous_subtypeVal)
  have dense : DenseRange C := by
    intro z
    rw [closure_subtype,← Set.range_comp]
    exact (dense_projectiveEntry (segre a b)) z.val
  have eq (z : U) : c (r z) = z.val := by
    refine dense.induction_on z (isClosed_eq (c.continuous.comp contR) continuous_subtypeVal) ?_
    intro x
    have ex : r (C x) = x := dEmb.injective ((R (C x)).trans (segreLeft_entry a b x))
    change c (r (C x)) = c x
    rw [ex]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact H x
  · intro hz
    exact ⟨r ⟨z,hz⟩,eq ⟨z,hz⟩⟩

theorem isOpenEmbedding_segreEntry (h : IsEmbedding (pi.comp a))
    (ho : IsOpen (Set.range (projectiveEntry a))) :
    IsOpenEmbedding (projectiveEntry (segre a b)) := by
  constructor
  · apply IsEmbedding.of_comp (projectiveEntry (segre a b)).continuous (segreLeft a b).continuous
    have eq : segreLeft a b ∘ projectiveEntry (segre a b) = projectiveEntry a :=
      funext (segreLeft_entry a b)
    rw [eq]
    exact projectiveEntry_isEmbedding h
  · rw [segreEntry_range a b h]
    exact ho.preimage (segreLeft a b).continuous

section AffineSegre
variable {L : Type*} [Fintype L]

def affineLift (f : C(X,L → ℂ)) : C(X,{u : Option L → ℂ // u ≠ 0}) :=
  ⟨fun x => ⟨homogenize (f x),homogenize_ne_zero (f x)⟩,
    (continuous_pi fun j => by cases j with
      | none => exact continuous_const
      | some i => exact (continuous_apply i).comp f.continuous).subtype_mk _⟩

@[simp] theorem pi_affineLift (f : C(X,L → ℂ)) (x : X) :
    pi (affineLift f x) = affine (f x) := rfl

theorem isOpenEmbedding_affineSegre {f : C(X,L → ℂ)} (hf : IsClosedEmbedding f) :
    IsOpenEmbedding (projectiveEntry (segre (affineLift f) b)) :=
  isOpenEmbedding_segreEntry (affineLift f) b (isEmbedding_affine.comp hf.isEmbedding)
    (isOpenEmbedding_toZ hf).isOpen_range

theorem affineSegreEntry_range {f : C(X,L → ℂ)} (hf : IsClosedEmbedding f) :
    Set.range (projectiveEntry (segre (affineLift f) b)) =
      {z | (partialTraceLeft (Option L) J z.val) none none ≠ 0} := by
  rw [segreEntry_range (affineLift f) b (isEmbedding_affine.comp hf.isEmbedding)]
  change (segreLeft (affineLift f) b) ⁻¹' Set.range (toZ f) = _
  rw [range_toZ hf]
  rfl

end AffineSegre

end LeanK6.ProjectiveChart
end

noncomputable section
namespace LeanK6.ProjectiveChart
open Set Filter Topology
open scoped BigOperators Topology Classical
variable {X I J : Type*} [TopologicalSpace X] [Fintype I] [Fintype J]

def partialTraceRight (I J : Type*) [Fintype I] :
    C((I × J → I × J → ℂ), J → J → ℂ) :=
  ⟨fun M j s => ∑ i, M (i,j) (i,s),
    continuous_pi fun j => continuous_pi fun s =>
      continuous_finsetSum _ fun i _ =>
        (continuous_apply (i,s)).comp (continuous_apply (i,j))⟩

theorem partialTraceRight_segre (u : C(X,{w : I → ℂ // w ≠ 0}))
    (v : C(X,{w : J → ℂ // w ≠ 0})) (x : X) :
    partialTraceRight I J (pi (segre u v x)) = pi (v x) := by
  funext j s
  change (∑ i, pi (segre u v x) (i,j) (i,s)) = _
  simp only [pi_segre,← Finset.sum_mul,pi_trace,one_mul]

variable (u : C(X,{w : I → ℂ // w ≠ 0})) (v : C(X,{w : J → ℂ // w ≠ 0}))

/-- Continuity of the polynomial identities extends the tensor projector identity to the
closure. -/
theorem segreClosure_factor {M : I × J → I × J → ℂ}
    (m : M ∈ projectiveClosure (segre u v)) (k l : I × J) :
    M k l = partialTraceLeft I J M k.1 l.1 * partialTraceRight I J M k.2 l.2 := by
  let B : Set (I × J → I × J → ℂ) :=
    {P | P k l = partialTraceLeft I J P k.1 l.1 * partialTraceRight I J P k.2 l.2}
  have hB : IsClosed B := by
    apply isClosed_eq ((continuous_apply l).comp (continuous_apply k))
    exact (((continuous_apply l.1).comp (continuous_apply k.1)).comp
      (partialTraceLeft I J).continuous).mul
      (((continuous_apply l.2).comp (continuous_apply k.2)).comp
        (partialTraceRight I J).continuous)
  apply closure_minimal ?_ hB m
  rintro _ ⟨x,rfl⟩
  change pi (segre u v x) k l =
    partialTraceLeft I J (pi (segre u v x)) k.1 l.1 *
      partialTraceRight I J (pi (segre u v x)) k.2 l.2
  rw [partialTraceLeft_segre,partialTraceRight_segre,pi_segre]

theorem partialTraceLeft_pivot_nonzero {M : I × J → I × J → ℂ}
    (m : M ∈ projectiveClosure (segre u v)) {k : I × J} (nk : M k k ≠ 0) :
    partialTraceLeft I J M k.1 k.1 ≠ 0 := by
  intro e
  exact nk ((segreClosure_factor u v m k k).trans (by rw [e,zero_mul]))

theorem partialTraceLeft_pivot_ratio {M : I × J → I × J → ℂ}
    (m : M ∈ projectiveClosure (segre u v)) {k : I × J} (nk : M k k ≠ 0) (i : I) :
    partialTraceLeft I J M i k.1 / partialTraceLeft I J M k.1 k.1 =
      M (i,k.2) k / M k k := by
  have eq1 := segreClosure_factor u v m (i,k.2) k
  have eq2 := segreClosure_factor u v m k k
  have nr : partialTraceRight I J M k.2 k.2 ≠ 0 := by
    intro e
    exact nk (eq2.trans (by rw [e,mul_zero]))
  rw [eq1,eq2]
  exact (mul_div_mul_right _ _ nr).symm

end LeanK6.ProjectiveChart
end

noncomputable section
namespace LeanK6.ProjectiveChart
open Set Topology
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {I J X : Type*} [Fintype I] [Fintype J] [TopologicalSpace X]

theorem projectiveClosure_subset (a : C(X,{x:I→ℂ // x≠0})) :
    projectiveClosure a ⊆ Set.range (pi (I:=I)) :=
  closure_minimal (fun _ ⟨x,e⟩=>⟨a x,e⟩) isCompact_range_pi.isClosed

theorem patchImage_closure (i : I) (S : Set (I→I→ℂ))
    (h : S ⊆ Set.range (pi (I:=I))) :
    patchImage i (closure S) = closure (patchImage i S) := by
  have op : IsOpen {M : I→I→ℂ | M i i ≠ 0} :=
    isOpen_ne_fun (continuous_apply_apply i i) continuous_const
  apply Set.Subset.antisymm
  · rintro _ ⟨M,hM,m,rfl⟩
    have hm := op.closure_inter (⟨hM,m⟩ :
      M∈closure S∩{M : I→I→ℂ | M i i≠0})
    apply closure_mono _ (mem_closure_image (patchRead_cont i m) hm)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,hz.2,rfl⟩
  · apply closure_minimal _ (patch_closed i isClosed_closure (closure_minimal h isCompact_range_pi.isClosed))
    rintro _ ⟨M,hM,m,rfl⟩
    exact ⟨M,subset_closure hM,m,rfl⟩

end LeanK6.ProjectiveChart
end
