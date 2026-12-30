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

public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveCharts

@[expose] public section

/-!
# Affine charts on the projective image of a point

Each standard open has sections whose values at the chosen point are
ratios of its homogeneous coordinates. All sections evaluate as polynomials
in those ratios, and each constant occurs. We first check these properties
in projective space, then restrict to the scheme-theoretic image.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
    {Y : Scheme.{0}}
variable (k) (v : I → K)

structure RatioCharts (γ : Spec (CommRingCat.of K) ⟶ Y) where
  U : I → Y.affineOpens
  mem : ∀ i, v i ≠ 0 → ⊤ ≤ γ ⁻¹ᵁ (U i).val
  ratio : ∀ i, I → Γ(Y,(U i).val)
  domain : ∀ (i j : I), Y.basicOpen (ratio i j) = (U j).val ⊓ (U i).val
  value : ∀ i (hi : v i ≠ 0) j,
    pointEval γ (U i).val (mem i hi) (ratio i j) = v j / v i
  polynomial : ∀ i (hi : v i ≠ 0) (r : Γ(Y,(U i).val)), ∃ p : MvPolynomial I k,
    pointEval γ (U i).val (mem i hi) r = aeval (fun l => v l / v i) p
  constant : ∀ i (hi : v i ≠ 0) (c : k), ∃ r : Γ(Y,(U i).val),
    pointEval γ (U i).val (mem i hi) r = algebraMap k K c

variable {k v} {γ : Spec (CommRingCat.of K) ⟶ Y}

set_option backward.isDefEq.respectTransparency false in
def RatioCharts.onImage (C : RatioCharts k v γ) : RatioCharts k v γ.toImage where
  U i := imageOpen γ (C.U i)
  mem i hi := point_mem_imageOpen γ (C.U i) (C.mem i hi)
  ratio i j := (γ.imageι.app (C.U i).val).hom (C.ratio i j)
  domain i j := by
    change γ.image.basicOpen (γ.imageι.app (C.U i).val (C.ratio i j)) = _
    rw [← Scheme.Hom.preimage_basicOpen, C.domain]
    rfl
  value i hi j := (imageOpen_eval γ (C.U i) (C.mem i hi) _).trans (C.value i hi j)
  polynomial i hi r := by
    obtain ⟨a,rfl⟩ := imageOpen_surjective γ (C.U i) r
    obtain ⟨p,hp⟩ := C.polynomial i hi a
    exact ⟨p,(imageOpen_eval γ (C.U i) (C.mem i hi) a).trans hp⟩
  constant i hi c := by
    obtain ⟨a,ha⟩ := C.constant i hi c
    exact ⟨_,(imageOpen_eval γ (C.U i) (C.mem i hi) a).trans ha⟩

theorem RatioCharts.injective [QuasiCompact γ] (C : RatioCharts k v γ)
    (i : I) (hi : v i ≠ 0) :
    Function.Injective (pointEval γ.toImage (C.onImage.U i).val (C.onImage.mem i hi)) :=
  imageOpen_eval_injective γ (C.U i) (C.mem i hi)

namespace ProjectiveImage

variable (k v) {o : I} (ho : v o ≠ 0)

theorem coordinate_formula {i : I} (hi : v i ≠ 0)
    (a : Away (grading I k) (X i)) :
    pointEval (projectivePoint k v ho) (standardOpen k i).val (point_in k v ho hi)
      ((standardRingIso k i).hom a) = evalChart k v hi a := by
  have h := pointEval_congr _ (projectivePoint_eq k v ho hi)
    (V := (standardOpen k i).val) (hγ := point_in k v ho hi) (hδ := point_mem_standardOpen k v hi)
  rw [h, pointEval_awayToSection]

def ambient : RatioCharts k v (projectivePoint k v ho) where
  U := standardOpen k
  mem i hi := point_in k v ho hi
  ratio i j := (standardRingIso k i).hom (Away.isLocalizationElem (X_mem k i) (X_mem k j))
  domain i j := basicOpen_awayToSection k i j
  value i hi j := (coordinate_formula k v ho hi _).trans (evalChart_var k v hi j)
  polynomial i hi r := by
    obtain ⟨a,rfl⟩ := (standardRingIso k i).commRingCatIsoToRingEquiv.surjective r
    obtain ⟨p,hp⟩ := evalChart_exists_poly k v hi a
    exact ⟨p,(coordinate_formula k v ho hi a).trans hp⟩
  constant i hi c := by
    obtain ⟨a,ha⟩ := evalChart_const k v hi c
    exact ⟨_,(coordinate_formula k v ho hi a).trans ha⟩

end ProjectiveImage
end ResolutionCharts
end

/-!
# A proper integral model of a tuple

On the standard affine charts of the scheme-theoretic image, the ratios of coordinates
determine the generators and the relations.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
variable (k) (v : I → K)

structure Model where
  space : Scheme.{0}
  base : space ⟶ Spec (CommRingCat.of k)
  point : Spec (CommRingCat.of K) ⟶ space
  proper : IsProper base
  integral : IsIntegral space
  over_base : point ≫ base = Spec.map (CommRingCat.ofHom (algebraMap k K))
  charts : RatioCharts k v point
  dense : ∀ i (hi : v i ≠ 0),
    Function.Injective (pointEval point (charts.U i).val (charts.mem i hi))

theorem model_exists [Finite I] {o : I} (ho : v o ≠ 0) : Nonempty (Model k v) :=
  ⟨⟨space k v ho, base k v ho, (projectivePoint k v ho).toImage,
    proper k v ho, integral k v ho, over_base k v ho, (ambient k v ho).onImage,
    (ambient k v ho).injective⟩⟩

variable {k v} (M : Model k v)

abbrev Model.evaluation {i : I} (hi : v i ≠ 0) :=
  pointEval M.point (M.charts.U i).val (M.charts.mem i hi)

theorem Model.evaluation_injective {i : I} (hi : v i ≠ 0) :
    Function.Injective (M.evaluation hi) := M.dense i hi

theorem Model.evaluation_coordinate {i : I} (hi : v i ≠ 0) (j : I) :
    M.evaluation hi (M.charts.ratio i j) = v j / v i := M.charts.value i hi j

theorem Model.evaluation_exists_poly {i : I} (hi : v i ≠ 0)
    (r : Γ(M.space,M.charts.U i)) :
    ∃ p : MvPolynomial I k, M.evaluation hi r = aeval (fun l => v l / v i) p :=
  M.charts.polynomial i hi r

theorem Model.exists_constant {i : I} (hi : v i ≠ 0) (c : k) :
    ∃ r, M.evaluation hi r = algebraMap k K c := M.charts.constant i hi c

end ResolutionCharts.ProjectiveImage
end

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace ProjectiveImage

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
variable (v : I → K) (M : Model k v)

/-- Simultaneous global generators of an ideal in the fixed projective model. -/
theorem generators [Finite I] [IsLocallyNoetherian (M.space)] (J : (M.space).IdealSheafData) :
    ∃ (d n : ℕ) (b : ∀ i : {i // v i ≠ 0}, Fin n → Γ(M.space, M.charts.U i.val)),
      (∀ i, Ideal.span (Set.range (b i)) = J.ideal (M.charts.U i.val)) ∧
      ∀ (i j : {l // v l ≠ 0}) (l : Fin n), v i.val ^ d * M.evaluation i.property (b i l) =
        v j.val ^ d * M.evaluation j.property (b j l) := by
  refine affine_generators (Y := M.space) (I := {l // v l ≠ 0})
    M.point
    (fun i : {i // v i ≠ 0} => M.charts.U i.val)
    (fun i => M.charts.mem i.val i.property)
    (fun i => M.evaluation_injective i.property)
    (fun i => v i.val) (fun i => i.property) ?_ J
  exact fun i j => ⟨M.charts.ratio j.val i.val, M.evaluation_coordinate j.property i.val,
    M.charts.domain j.val i.val⟩

end ProjectiveImage

end ResolutionCharts
end

/-!
# The affine variety inside its projective closure

The distinguished chart is the given smooth affine variety. Every ideal sheaf
supported on the complement yields a family of regular functions generating
the unit ideal there and simultaneously generating the ideal in all the other
standard affine charts after dividing by a common power of the pivot.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (ho1 : v o = 1)
    (q : A →ₐ[k] K)

include ho1 in
theorem origin_equiv (hq : Function.Injective q)
    (f : I → A) (hv : ∀ i, v i = q (f i))
    (hgen : Algebra.adjoin k (Set.range f) = ⊤) :
    ∃ e : Γ(M.space, M.charts.U o) ≃+* A,
      ∀ r, q (e r) = M.evaluation ho r := by
  refine equiv_of_generators (M.evaluation ho) q (M.evaluation_injective ho)
    hq f hgen ?_ (M.exists_constant ho) ?_
  · intro i
    refine ⟨M.charts.ratio o i, ?_⟩
    rw [Model.evaluation_coordinate, ho1, div_one, hv]
  · intro r
    obtain ⟨p,hp⟩ := M.evaluation_exists_poly ho r
    refine ⟨p, ?_⟩
    have hs : (fun i => v i / v o) = fun i => q (f i) := by
      funext i
      rw [ho1, div_one, hv]
    rw [hs] at hp
    exact hp

theorem origin_smooth [Algebra.Smooth k A] (hq : Function.Injective q)
    (e : Γ(M.space, M.charts.U o) ≃+* A)
    (he : ∀ r, q (e r) = M.evaluation ho r) :
    Smooth ((M.charts.U o).property.fromSpec ≫ M.base) :=
  smooth_chart_of_equiv _ _ (M.over_base) q hq _ (M.charts.mem o ho) e he

include ho1 in
theorem origin_generators [Finite I] [IsLocallyNoetherian (M.space)]
    (e : Γ(M.space, M.charts.U o) ≃+* A)
    (he : ∀ r, q (e r) = M.evaluation ho r)
    (J : (M.space).IdealSheafData)
    (hJ : ∀ y ∈ (M.charts.U o).val, y ∉ J.support) :
    ∃ (d n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ i (hi : v i ≠ 0), ∃ b : Fin n → Γ(M.space, M.charts.U i),
        Ideal.span (Set.range b) = J.ideal (M.charts.U i) ∧
        ∀ j, v i ^ d * M.evaluation hi (b j) = q (g j) := by
  obtain ⟨d,n,b,hb,hscale⟩ := generators v M J
  let t : {i // v i ≠ 0} := ⟨o,ho⟩
  refine ⟨d,n,e.toRingHom ∘ b t, ?_, ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span, hb]
    change (J.ideal (M.charts.U o)).map e.toRingHom = ⊤
    rw [ideal_eq_top_of_disjoint J _ hJ, Ideal.map_top]
  · intro i hi
    refine ⟨b ⟨i,hi⟩, hb _, fun j => ?_⟩
    change v i ^ d * M.evaluation hi (b ⟨i,hi⟩ j) = q (e (b t j))
    rw [he]
    have h := hscale ⟨i,hi⟩ t j
    change _ = v o ^ d * M.evaluation ho (b t j) at h
    rw [ho1, one_pow, one_mul] at h
    exact h

end ResolutionCharts.ProjectiveImage
end

/-!
# Coordinate rings of the charts of a modification

Take an ideal sheaf on the projective image supported outside the original
affine open. Simultaneously in all charts we present its affine blowup
algebras by the Segre coordinates of the original tuple and a second tuple
of regular functions. The presentation identifies the equation of the
boundary as well as the ideal of the chart.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveImage

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {I k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
    (v : I → K) (M : Model k v) {o : I} (ho : v o ≠ 0) (ho1 : v o = 1) (q : A →ₐ[k] K)
    (hq : Function.Injective q) (f : I → A) (hv : ∀ i, v i = q (f i))

include hq hv in
theorem presentation (o : I) {B : Type} (g : B → A) (i : I) (j : B)
    (hi : v i ≠ 0) (hj : q (g j) ≠ 0)
    (J : (M.space).IdealSheafData)
    (b : B → Γ(M.space, M.charts.U i))
    (hb : Ideal.span (Set.range b) = J.ideal (M.charts.U i))
    (d : ℕ) (hscale : ∀ l, v i ^ d * M.evaluation hi (b l) = q (g l)) :
    let R := Γ(M.space, M.charts.U i)
    let T := ↥(centerChart (J.ideal (M.charts.U i)) (b j))
    ∃ φ : MvPolynomial (I × B) k →+* T, Function.Surjective φ ∧
      RingHom.ker φ = chartIdeal k (productFamily f g) (i,j) ∧
      φ (X (o,j)) = algebraMap R T (M.charts.ratio i o) ∧
      ∀ c : k, φ (C c) = algebraMap R T
        ((Spec.preimage ((M.charts.U i).property.fromSpec ≫ M.base)).hom c) := by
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
  obtain ⟨φ,hφ,hker,hrow,hcoeff⟩ := centerChart_presentation q hq f g i j
    ((hv i).symm.trans_ne hi) hj (M.evaluation hi)
    (M.evaluation_injective hi) (fun l => ⟨_,hcoord l⟩) (M.exists_constant hi)
    hpoly (J.ideal (M.charts.U i)) b hb d hs
  refine ⟨φ,hφ,hker,hrow o _ (hcoord o),fun c => hcoeff c _ ?_⟩
  exact RingHom.congr_fun (pointEval_over_base M.point (M.charts.mem i hi)
    (M.charts.U i).property M.base M.over_base) c

include hq hv ho1 in
theorem presentations_of_center [Finite I] [IsLocallyNoetherian (M.space)]
    (e : Γ(M.space, M.charts.U o) ≃+* A)
    (he : ∀ r, q (e r) = M.evaluation ho r)
    (J : (M.space).IdealSheafData)
    (hJ : ∀ y ∈ (M.charts.U o).val, y ∉ J.support) :
    ∃ (n : ℕ) (g : Fin n → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ (i : I) (j : Fin n) (x : I × Fin n → k),
        x ∈ zeroLocus k (chartIdeal k (productFamily f g) (i,j)) →
        let R := Γ(M.space, M.charts.U i)
        let H := J.ideal (M.charts.U i)
        ∃ b : R, b ∈ H ∧
          ∃ φ : MvPolynomial (I × Fin n) k →+* centerChart H b, Function.Surjective φ ∧
            RingHom.ker φ = chartIdeal k (productFamily f g) (i,j) ∧
            φ (X (o,j)) = algebraMap R (centerChart H b) (M.charts.ratio i o) ∧
            ∀ c : k, φ (C c) = algebraMap R (centerChart H b)
              ((Spec.preimage ((M.charts.U i).property.fromSpec ≫ M.base)).hom c) := by
  obtain ⟨d,n,g,hg,hlocal⟩ := origin_generators v M ho ho1 q e he J hJ
  refine ⟨n,g,hg,?_⟩
  intro i j x hx
  obtain ⟨hi,hj⟩ := pivot_ne q hq f g i j x hx
  have hi' : v i ≠ 0 := (hv i).trans_ne hi
  obtain ⟨b,hb,hscale⟩ := hlocal i hi'
  have hbj : b j ∈ J.ideal (M.charts.U i) := by
    rw [← hb]
    exact Ideal.subset_span (Set.mem_range_self _)
  exact ⟨b j,hbj,presentation v M q hq f hv o g i j hi' hj J b hb d hscale⟩

end ResolutionCharts.ProjectiveImage
end
