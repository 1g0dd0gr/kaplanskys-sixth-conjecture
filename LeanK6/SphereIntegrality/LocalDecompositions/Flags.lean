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
public import LeanK6.SphereIntegrality.LocalDecompositions.Align

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Module Finset HarmonicMaps

namespace Pieces
variable {K W ι : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype ι]
    {D Q R : Pieces K W ι} {s : ι → ℝ}

def Equivalent (D Q : Pieces K W ι) : Prop :=
  ∃ L : W ≃ₗ[K] W, ∀ i u, Q.atIndex i (L u) = L (D.atIndex i u)

theorem Equivalent.refl (D : Pieces K W ι) : D.Equivalent D :=
  ⟨LinearEquiv.refl K W, fun _ _ => rfl⟩

theorem Equivalent.symm (e : D.Equivalent Q) : Q.Equivalent D := by
  obtain ⟨L,h⟩ := e
  refine ⟨L.symm,fun i u => L.injective ?_⟩
  rw [← h,L.apply_symm_apply,L.apply_symm_apply]

theorem Equivalent.trans (e : D.Equivalent Q) (f : Q.Equivalent R) : D.Equivalent R := by
  obtain ⟨L,h⟩ := e
  obtain ⟨M,k⟩ := f
  exact ⟨L.trans M,fun i u => (k i (L u)).trans (congrArg M (h i u))⟩

def Opposed (D Q : Pieces K W ι) (s : ι → ℝ) : Prop :=
  ∀ u, u ≠ 0 → ∃ i j, D.atIndex i u ≠ 0 ∧ Q.atIndex j u ≠ 0 ∧ s i ≤ s j

def Slice (D Q : Pieces K W ι) (s : ι → ℝ) (i : ι) (u : W) : Prop :=
  (∀ j, D.atIndex j u ≠ 0 → s i ≤ s j) ∧ (∀ j, Q.atIndex j u ≠ 0 → s j ≤ s i)

def cutMap (D Q : Pieces K W ι) (s : ι → ℝ) (L : W ≃ₗ[K] W) (i : ι) : W →ₗ[K] W :=
  ∑ j, if s j ≤ s i then D.atIndex j else L.symm.toLinearMap.comp (Q.atIndex j)

theorem cut_at {L : W ≃ₗ[K] W} (e : ∀ i u, Q.atIndex i (L u) = L (D.atIndex i u))
    (i : ι) (u : W) (j : ι) : D.atIndex j (D.cutMap Q s L i u) =
      if s j ≤ s i then D.atIndex j u else L.symm (Q.atIndex j u) := by
  rw [cutMap,LinearMap.sum_apply]
  have r (j : ι) : (if s j ≤ s i then D.atIndex j else
      L.symm.toLinearMap.comp (Q.atIndex j)) u ∈ D.space j := by
    split_ifs
    · exact D.mem j _
    · refine ⟨L.symm u,L.injective ?_⟩
      rw [← e,L.apply_symm_apply]
      exact (L.apply_symm_apply _).symm
  rw [D.project_sum r]
  split_ifs <;> rfl

theorem cut_bij [FiniteDimensional K W] (o : D.Opposed Q s) {L : W ≃ₗ[K] W}
    (e : ∀ i u, Q.atIndex i (L u) = L (D.atIndex i u)) (i : ι) :
    Function.Bijective (D.cutMap Q s L i) := by
  suffices h : Function.Injective (D.cutMap Q s L i) from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  by_contra ne
  obtain ⟨a,b,ha,hb,l⟩ := o u ne
  have k (j : ι) := cut_at (s := s) e i u j
  by_cases r : s a ≤ s i
  · have f := k a
    rw [hu,map_zero,ite_eq_left r] at f
    exact ha f.symm
  · have f := k b
    rw [hu,map_zero,ite_eq_right (not_le.mpr ((lt_of_not_ge r).trans_le l))] at f
    exact hb ((map_eq_zero_iff L.symm L.symm.injective).mp f.symm)

theorem slices [FiniteDimensional K W] (o : D.Opposed Q s) (g : D.Equivalent Q) :
    ∃ L : ι → W ≃ₗ[K] W, ∀ i u, u ∈ D.space i →
      D.Slice Q s i (L i u) ∧ D.atIndex i (L i u) = u := by
  obtain ⟨L,e⟩ := g
  let T (i : ι) := LinearEquiv.ofBijective _ (cut_bij o e i)
  refine ⟨fun i => (T i).symm,fun i u hu => ?_⟩
  let v := (T i).symm u
  have cut : D.cutMap Q s L i v = u := (T i).apply_symm_apply u
  have h (j : ι) := cut_at (s := s) e i v j
  constructor
  · constructor
    · intro j ne
      by_contra! lt
      have a := h j
      rw [cut,D.off (ne_of_apply_ne s lt.ne) hu,ite_eq_left lt.le] at a
      exact ne a.symm
    · intro j ne
      by_contra! lt
      have a := h j
      rw [cut,D.off (ne_of_apply_ne s lt.ne') hu,ite_eq_right (not_le.mpr lt)] at a
      exact ne ((map_eq_zero_iff L.symm L.symm.injective).mp a.symm)
  · have a := h i
    rw [cut,D.fixed hu,ite_eq_left le_rfl] at a
    exact a.symm


def joinSlices (D : Pieces K W ι) (L : ι → W ≃ₗ[K] W) : W →ₗ[K] W :=
  ∑ i, (L i).toLinearMap.comp (D.atIndex i)

theorem decomposition [FiniteDimensional K W] (o : D.Opposed Q s) (g : D.Equivalent Q)
    (inj : Function.Injective s) :
    ∃ B : Pieces K W ι, ∀ i u, u ∈ B.space i → D.Slice Q s i u := by
  classical
  obtain ⟨L,h⟩ := slices o g
  let A := D.joinSlices L
  have a (u : W) : A u = ∑ i, L i (D.atIndex i u) := by
    simp only [A,joinSlices,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  have mono : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro u hu
    by_contra ne
    let t := univ.filter fun i => D.atIndex i u ≠ 0
    have nt : t.Nonempty := by
      by_contra! emp
      apply ne
      rw [← D.total u]
      exact sum_eq_zero fun i hi => by
        by_contra r
        have b : i ∈ t := mem_filter.mpr ⟨hi,r⟩
        exact Finset.notMem_empty i (emp ▸ b)
    obtain ⟨i,hi,min⟩ := exists_min_image t s nt
    have r := congrArg (D.atIndex i) hu
    rw [a,map_sum,map_zero,sum_eq_single_of_mem i (mem_univ _)] at r
    · rw [(h i _ (D.mem i u)).2] at r
      exact (mem_filter.mp hi).2 r
    intro j hj neq
    by_cases z : D.atIndex j u = 0
    · rw [z,map_zero,map_zero]
    by_contra c
    exact neq (inj (le_antisymm ((h j _ (D.mem j u)).1.1 i c)
      (min j (mem_filter.mpr ⟨hj,z⟩))))
  let T := LinearEquiv.ofBijective A (show Function.Bijective A from
    ⟨mono,LinearMap.injective_iff_surjective.mp mono⟩)
  refine ⟨D.move T,fun i u hu => ?_⟩
  obtain ⟨v,rfl⟩ := T.surjective u
  have hv := (D.move_mem T i v).mp hu
  change Slice D Q s i (A v)
  rw [a,sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by rw [D.off ne hv,map_zero]),D.fixed hv]
  exact (h i v hv).1

end Pieces

end Tilt
end SphereIntegrality
end
