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

public import Hironaka.Scheme.BlowUp.Glue.GlobalCharts
public import LeanK6.Rigidity.ResolutionOfPairs.ChartLift
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveAtlas

@[expose] public section

/-!
# The normalized affine charts form a cover

A tuple obtained by clearing denominators on the projective image gives
generators of the center ideal on every standard affine open. The blowup
charts indexed by these generators cover. A chart containing a point has
nonzero denominator, so it appears among the active projective pivots.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.IdealSheafData

theorem denominator_ne_of_point {R : Type} [CommRing R] (H : Ideal R) (a : R)
    (t : PrimeSpectrum (affineBlowUpAlgebra H a)) : a ≠ 0 := by
  intro ha
  have hn := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := H) (a := a)
  have he : (1 : affineBlowUpAlgebra H a) = 0 := by
    apply (mem_nonZeroDivisors_iff.mp hn).2
    rw [one_mul]
    exact (congrArg (algebraMap R (affineBlowUpAlgebra H a)) ha).trans (map_zero _)
  have ht : t.asIdeal.IsPrime := inferInstance
  apply ht.ne_top
  rw [Ideal.eq_top_iff_one, he]
  exact t.asIdeal.zero_mem

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (ho1 : v o = 1)
    (q : A →ₐ[k] K) (hq : Function.Injective q) (f : I → A) (hv : ∀ i, v i = q (f i))

include hq hv ho1 in
set_option backward.isDefEq.respectTransparency false in
theorem atlas_of_resolved_image [Finite I] [IsLocallyNoetherian (M.space)]
    (cover : ∀ y : M.space, ∃ i : I, v i ≠ 0 ∧ y ∈ (M.charts.U i).val)
    (e : Γ(M.space, M.charts.U o) ≃+* A)
    (he : ∀ r, q (e r) = M.evaluation ho r)
    (J : M.space.IdealSheafData)
    (hJ : ∀ y ∈ (M.charts.U o).val, y ∉ J.support)
    (E : J.blowUp.IdealSheafData)
    (hs : ∀ z : J.blowUp, z ∈ E.support ↔ J.blowUpπ z ∉ (M.charts.U o).val)
    (j : Spec (CommRingCat.of A) ⟶ J.blowUp)
    (hγ : (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j) ≫ J.blowUpπ = M.point) :
    ∃ (n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      Nonempty (ProjectiveAtlas q (productFamily f g) (fun t => X (o,t.2))
        (J.blowUpπ ≫ M.base) j E) := by
  obtain ⟨d,n,g,hg,hlocal⟩ := origin_generators v M ho ho1 q e he J hJ
  choose b hb hscale using hlocal
  have hmem (i : I) (hi : v i ≠ 0) (l : Fin n) : b i hi l ∈ J.ideal (M.charts.U i) := by
    rw [← hb i hi]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hleft (t : I × Fin n) (h : q (productFamily f g t) ≠ 0) : v t.1 ≠ 0 := by
    rw [productFamily, map_mul] at h
    exact (hv t.1).trans_ne (mul_ne_zero_iff.mp h).1
  have hright (t : I × Fin n) (h : q (productFamily f g t) ≠ 0) : q (g t.2) ≠ 0 := by
    rw [productFamily, map_mul] at h
    exact (mul_ne_zero_iff.mp h).2
  have hall := fun (t : I × Fin n) (h : q (productFamily f g t) ≠ 0) =>
    lift_chart v M ho q hq f hv J hJ E hs _ hγ g t.1 t.2 (hleft t h) (hright t h)
      (b t.1 (hleft t h)) (hb _ _) (hmem _ _ _) d (hscale _ _)
  choose ι ξ himm hbase hbd hinj hev hgen hr using hall
  refine ⟨n,g,hg,⟨⟨ι,himm,hbase,hbd,?_,ξ,hinj,hev,hgen⟩⟩⟩
  intro z
  obtain ⟨i,hi,hzi⟩ := cover (J.blowUpπ z)
  let U := M.charts.U i
  let c : Fin n → J.ideal U := fun l => ⟨b i hi l,hmem i hi l⟩
  have hc : Ideal.span (Subtype.val '' Set.range c) = J.ideal U := by
    rw [← Set.range_comp]
    exact hb i hi
  have hzc : z ∈ ⋃ a ∈ Set.range c, Set.range (blowUp.chart J U a) := by
    rw [blowUp.iUnion_range_chart_of_span_eq J U _ hc]
    exact hzi
  obtain ⟨a,⟨l,rfl⟩,hz⟩ := Set.mem_iUnion₂.mp hzc
  obtain ⟨t,ht⟩ := hz
  have hbl : b i hi l ≠ 0 := denominator_ne_of_point (J.ideal U) (b i hi l) t
  have hgl : q (g l) ≠ 0 := by
    rw [← hscale i hi l]
    exact mul_ne_zero (pow_ne_zero _ hi)
      (fun h => hbl ((map_eq_zero_iff _ (M.evaluation_injective hi)).mp h))
  have h : q (productFamily f g (i,l)) ≠ 0 := by
    rw [productFamily, map_mul]
    exact mul_ne_zero ((hv i).symm.trans_ne hi) hgl
  refine ⟨(i,l),h,?_⟩
  rw [hr]
  exact ⟨t,ht⟩

end ResolutionCharts.ProjectiveImage
end
