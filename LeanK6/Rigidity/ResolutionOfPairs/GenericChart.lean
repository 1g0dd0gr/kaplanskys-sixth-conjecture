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

public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveModel

@[expose] public section

/-!
# The same generic point on the charts of a modification

In addition to presenting the coordinate ring, keep its map to the
function field. On the first chart this is the given point of the
projective image. On the Segre coordinates the value is the ratio of
the corresponding products of sections.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (ho1 : v o = 1) (q : A →ₐ[k] K)
    (hq : Function.Injective q) (f : I → A) (hv : ∀ i, v i = q (f i))

include hq hv in
theorem presentation_generic (o : I) {B : Type} (g : B → A) (i : I) (j : B)
    (hi : v i ≠ 0) (hj : q (g j) ≠ 0)
    (J : (M.space).IdealSheafData)
    (b : B → Γ(M.space, M.charts.U i))
    (hb : Ideal.span (Set.range b) = J.ideal (M.charts.U i))
    (d : ℕ) (hscale : ∀ l, v i ^ d * M.evaluation hi (b l) = q (g l)) :
    let R := Γ(M.space, M.charts.U i)
    let T := ↥(centerChart (J.ideal (M.charts.U i)) (b j))
    ∃ (φ : MvPolynomial (I × B) k →+* T) (e : T →+* K), Function.Surjective φ ∧
      RingHom.ker φ = chartIdeal k (productFamily f g) (i,j) ∧
      φ (X (o,j)) = algebraMap R T (M.charts.ratio i o) ∧
      (∀ c : k, φ (C c) = algebraMap R T
        ((Spec.preimage ((M.charts.U i).property.fromSpec ≫ M.base)).hom c)) ∧
      Function.Injective e ∧ (∀ r, e (algebraMap R T r) = M.evaluation hi r) ∧
      ∀ p, e (φ p) = aeval (normalized (productFamily f g) (i,j) q) p := by
  have hcoord (l : I) :
      M.evaluation hi (M.charts.ratio i l) = normalized f i q l := by
    rw [Model.evaluation_coordinate, hv l, hv i]
    rfl
  have hpoly (r : Γ(M.space, M.charts.U i)) :
      ∃ p : MvPolynomial I k, M.evaluation hi r = aeval (normalized f i q) p := by
    obtain ⟨p,hp⟩ := M.evaluation_exists_poly hi r
    refine ⟨p,?_⟩
    have hs : (fun l => v l / v i) = normalized f i q := by
      funext l
      rw [hv l, hv i]
      rfl
    rw [hs] at hp
    exact hp
  have hs (l : B) : q (f i) ^ d * M.evaluation hi (b l) = q (g l) := by
    rw [← hv i]
    exact hscale l
  let H := J.ideal (M.charts.U i)
  have ha : M.evaluation hi (b j) ≠ 0 := by
    intro h
    exact hj (by rw [← hscale, h, mul_zero])
  have hi' := (hv i).symm.trans_ne hi
  have hden : q (productFamily f g (i,j)) ≠ 0 := by
    rw [productFamily, map_mul]
    exact mul_ne_zero hi' hj
  have hinj := evalCenterChart_injective H (M.evaluation hi) ha (M.evaluation_injective hi)
  obtain ⟨φ,hφ,hφe⟩ := exists_surjection_of_equal_range (productEval q f g i j)
    (evalCenterChart H (M.evaluation hi) ha) hinj
    (chart_range_eq q f g i j (M.evaluation hi) H b hi' hj
      (fun l => ⟨_,hcoord l⟩) (M.exists_constant hi) hpoly hb d hs ha)
  refine ⟨φ,_,hφ,?_,?_,?_,hinj,evalCenterChart_algebraMap _ _ _,hφe⟩
  · rw [chartIdeal_eq_ker _ _ q hq hden]
    change RingHom.ker φ = RingHom.ker (productEval q f g i j)
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← hφe, map_eq_zero_iff _ hinj]
  · apply hinj
    rw [hφe, Product.eval_first q f g i j hj, evalCenterChart_algebraMap, hcoord]
  · intro c
    apply hinj
    rw [hφe, Product.eval_C, evalCenterChart_algebraMap]
    exact (RingHom.congr_fun (pointEval_over_base M.point (M.charts.mem i hi)
      (M.charts.U i).property M.base M.over_base) c).symm

end ResolutionCharts.ProjectiveImage
end
