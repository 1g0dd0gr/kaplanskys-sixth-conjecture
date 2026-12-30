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
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Ideal sheaves on a finite family of principal charts

Pulling regular functions back along one field-valued point identifies restrictions
on overlaps. On an affine chart the restriction of an ideal to a basic open is
its localization, so clearing one power suffices in the compatibility condition
for simultaneous generators.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {Y : Scheme.{0}}

/-- Evaluation on an open containing the image of a field-valued point. -/
def pointEval (γ : Spec (CommRingCat.of K) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ γ ⁻¹ᵁ U) :
    Γ(Y, U) →+* K :=
  (γ.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom).hom

theorem pointEval_res (γ : Spec (CommRingCat.of K) ⟶ Y) {U V : Y.Opens}
    (h : U ≤ V) (hU : ⊤ ≤ γ ⁻¹ᵁ U) (hV : ⊤ ≤ γ ⁻¹ᵁ V) (s : Γ(Y, V)) :
    pointEval γ U hU ((Y.presheaf.map (homOfLE h).op).hom s) = pointEval γ V hV s := by
  change (Y.presheaf.map (homOfLE h).op ≫ γ.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso _).hom) s = _
  rw [Scheme.Hom.map_appLE_assoc]
  rfl

theorem ideal_eq_top_of_disjoint (J : Y.IdealSheafData) (U : Y.affineOpens)
    (h : ∀ y ∈ U.val, y ∉ J.support) : J.ideal U = ⊤ := by
  rw [← Ideal.span_eq (J.ideal U), ← U.property.self_le_iSup_basicOpen_iff]
  intro y hy
  by_contra hn
  apply h y hy
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hy, Scheme.mem_zeroLocus_iff]
  intro s hs hs'
  exact hn ((le_iSup (fun t : J.ideal U => Y.basicOpen t.val) ⟨s, hs⟩) hs')

set_option backward.isDefEq.respectTransparency false in
theorem exists_on_overlap (γ : Spec (CommRingCat.of K) ⟶ Y)
    (U V : Y.affineOpens) (hU : ⊤ ≤ γ ⁻¹ᵁ U.val) (hV : ⊤ ≤ γ ⁻¹ᵁ V.val)
    (t : Γ(Y, V)) (ht : Y.basicOpen t = U.val ⊓ V.val)
    (J : Y.IdealSheafData) (s : Γ(Y,U)) (hs : s ∈ J.ideal U) :
    ∃ n : ℕ, ∃ b ∈ J.ideal V, pointEval γ V.val hV b =
      pointEval γ V.val hV t ^ n * pointEval γ U.val hU s := by
  let W := Y.affineBasicOpen t
  have hWU : W ≤ U := ht.trans_le inf_le_left
  have hWV : W ≤ V := Y.affineBasicOpen_le t
  have hW : ⊤ ≤ γ ⁻¹ᵁ W.val := by
    intro y hy
    change γ y ∈ Y.basicOpen t
    rw [ht]
    exact ⟨hU hy, hV hy⟩
  let r := (Y.presheaf.map (homOfLE (X := Y.Opens) hWV).op).hom
  let z := (Y.presheaf.map (homOfLE (X := Y.Opens) hWU).op).hom s
  have hz : z ∈ (J.ideal V).map r := by
    rw [show (J.ideal V).map r = J.ideal W from J.map_ideal hWV]
    exact J.ideal_le_comap_ideal hWU hs
  let := r.toAlgebra
  have := V.property.isLocalization_of_eq_basicOpen t (homOfLE (X := Y.Opens) hWV) rfl
  obtain ⟨⟨⟨b,hb⟩, ⟨_,n,rfl⟩⟩,heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (.powers t) Γ(Y, W)).mp hz
  refine ⟨n,b,hb,?_⟩
  change z * r (t ^ n) = r b at heq
  have hh := congrArg (pointEval γ W.val hW) heq
  rw [map_mul, pointEval_res γ hWU hW hU, pointEval_res γ hWV hW hV,
    pointEval_res γ hWV hW hV, map_pow, mul_comm] at hh
  exact hh.symm

variable {I : Type} [Finite I]

theorem affine_generators [IsLocallyNoetherian Y]
    (γ : Spec (CommRingCat.of K) ⟶ Y)
    (U : I → Y.affineOpens) (hU : ∀ i, ⊤ ≤ γ ⁻¹ᵁ (U i).val)
    (he : ∀ i, Function.Injective (pointEval γ (U i).val (hU i)))
    (x : I → K) (hx : ∀ i, x i ≠ 0)
    (ratio : ∀ i j, ∃ t : Γ(Y, U j),
      pointEval γ (U j).val (hU j) t = x i / x j ∧ Y.basicOpen t = (U i).val ⊓ (U j).val)
    (J : Y.IdealSheafData) :
    ∃ (d n : ℕ) (b : ∀ i, Fin n → Γ(Y, U i)),
      (∀ i, Ideal.span (Set.range (b i)) = J.ideal (U i)) ∧
      ∀ i j l, x i ^ d * pointEval γ (U i).val (hU i) (b i l) =
        x j ^ d * pointEval γ (U j).val (hU j) (b j l) := by
  apply simultaneous_generators (R := fun i => Γ(Y, U i))
    (fun i => pointEval γ (U i).val (hU i)) he x hx _ (fun i => J.ideal (U i))
  · intro i
    have := IsLocallyNoetherian.component_noetherian (U i)
    exact Ideal.fg_of_isNoetherianRing _
  · intro i j s hs
    obtain ⟨t, heval, hop⟩ := ratio i j
    rw [← heval]
    exact exists_on_overlap γ _ _ (hU i) (hU j) t hop J s hs
  · intro i j
    obtain ⟨t, heval, _⟩ := ratio i j
    exact ⟨t, heval⟩

end ResolutionCharts
end

/-!
# Evaluating a standard projective chart in a field

The homogeneous localization at a coordinate maps into the field where the
coordinates take their values. The image consists precisely of polynomial
expressions in the normalized coordinates.
-/

noncomputable section
namespace ResolutionCharts

attribute [local instance] MvPolynomial.gradedAlgebra

open HomogeneousLocalization MvPolynomial

variable {k K I : Type} [Field k] [Field K]

abbrev grading (I k : Type) [Field k] := homogeneousSubmodule I k

theorem X_mem (k : Type) [Field k] (i : I) : X i ∈ grading I k 1 :=
  isHomogeneous_X k i

def evalAway (ρ : MvPolynomial I k →+* K) {f : MvPolynomial I k} (hf : ρ f ≠ 0) :
    Away (grading I k) f →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away f) f hf.isUnit).comp (algebraMap _ _)

section EvalAway

variable (ρ : MvPolynomial I k →+* K) {f g x : MvPolynomial I k}
    (hf : ρ f ≠ 0) (hg : ρ g ≠ 0) (hx : ρ x ≠ 0)

theorem evalAway_mk {d : ℕ} (hdeg : f ∈ grading I k d)
    (n : ℕ) (a : MvPolynomial I k) (ha : a ∈ grading I k (n • d)) :
    evalAway ρ hf (Away.mk _ hdeg n a ha) = ρ a / (ρ f) ^ n := by
  rw [eq_div_iff (pow_ne_zero n hf)]
  let L : Localization.Away f →+* K := IsLocalization.Away.lift f hf.isUnit
  change L (Away.mk _ hdeg n a ha).val * _ = _
  rw [Away.val_mk, Localization.mk_eq_mk', ← map_pow, ← IsLocalization.Away.lift_eq
    (S := Localization.Away f) f hf.isUnit (f ^ n)]
  change L _ * L _ = _
  rw [← map_mul, IsLocalization.mk'_spec]
  exact IsLocalization.Away.lift_eq f hf.isUnit a

theorem evalAway_comp_awayMap {d e : ℕ} (hdeg : f ∈ grading I k d)
    (gdeg : g ∈ grading I k e) (he : x = f * g) :
    (evalAway ρ hx).comp (awayMap _ gdeg he) = evalAway ρ hf := by
  ext z
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ hdeg z
  have hgn : ρ g ≠ 0 := (mul_ne_zero_iff.mp (by rwa [← map_mul, ← he])).2
  rw [RingHom.comp_apply, awayMap_mk, evalAway_mk, evalAway_mk,
    he, map_mul, map_pow, map_mul, mul_pow, mul_div_mul_right _ _ (pow_ne_zero n hgn)]

end EvalAway

variable [Algebra k K]

/-- Evaluation at a homogeneous tuple, restricted to the chart indexed by `i`. -/
def evalChart (k : Type) [Field k] [Algebra k K] (v : I → K) {i : I} (hi : v i ≠ 0) :
    Away (grading I k) (X i) →+* K :=
  evalAway (aeval (R := k) v).toRingHom (by change aeval v (X i : MvPolynomial I k) ≠ 0
                                            rwa [aeval_X])

variable (k) (v : I → K) {i : I} (hi : v i ≠ 0)

theorem evalChart_var (j : I) :
    evalChart k v hi (Away.isLocalizationElem (X_mem k i) (X_mem k j)) = v j / v i := by
  rw [evalChart, Away.isLocalizationElem, evalAway_mk]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pow_one, aeval_X]

theorem evalChart_const (a : k) :
    ∃ z, evalChart k v hi z = algebraMap k K a := by
  refine ⟨Away.mk _ (X_mem k i) 0 (C a) (by simp), ?_⟩
  rw [evalChart, evalAway_mk, pow_zero, div_one]
  exact aeval_C v a

theorem evalChart_exists_poly (z : Away (grading I k) (X i)) :
    ∃ p : MvPolynomial I k, evalChart k v hi z = aeval (fun j => v j / v i) p := by
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ (X_mem k i) z
  refine ⟨a, ?_⟩
  rw [evalChart, evalAway_mk]
  change aeval v a / (aeval v (X i : MvPolynomial I k)) ^ n = _
  rw [aeval_X]
  have hhom : a.IsHomogeneous n := by
    simpa [grading, mem_homogeneousSubmodule] using ha
  have hm := (hhom.map (algebraMap k K)).eval_smul (v i) (fun j => v j / v i)
  have hsm : v i • (fun j => v j / v i) = v :=
    funext fun j => mul_div_cancel₀ _ hi
  rw [hsm, eval_map, eval_map, mul_comm] at hm
  exact (div_eq_iff (pow_ne_zero n hi)).mpr hm

end ResolutionCharts
end

/-!
# The field-valued point of projective space defined by a homogeneous tuple

Construct the point in any nonvanishing chart. The morphisms to projective space
from two such charts coincide because both come from the chart of the product.
-/

noncomputable section
namespace ResolutionCharts

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

variable {I k K : Type} [Field k] [Field K] [Algebra k K]

abbrev standardOpen (k : Type) [Field k] (i : I) :
    (Proj (grading I k)).affineOpens :=
  ⟨Proj.basicOpen _ (X i), Proj.isAffineOpen_basicOpen _ _ (X_mem k i) zero_lt_one⟩

def projectivePoint (k : Type) [Field k] [Algebra k K] (v : I → K) {i : I} (hi : v i ≠ 0) :
    Spec (CommRingCat.of K) ⟶ Proj (grading I k) :=
  Spec.map (CommRingCat.ofHom (evalChart k v hi)) ≫
    Proj.awayι _ _ (X_mem k i) zero_lt_one

variable (k) (v : I → K) {i j : I} (hi : v i ≠ 0) (hj : v j ≠ 0)

set_option backward.isDefEq.respectTransparency false in
theorem projectivePoint_eq (hi : v i ≠ 0) (hj : v j ≠ 0) :
    projectivePoint k v hi = projectivePoint k v hj := by
  let ρ := (aeval (R := k) v).toRingHom
  have hx : ρ (X i * X j) ≠ 0 := by
    change aeval v (X i * X j : MvPolynomial I k) ≠ 0
    rw [map_mul, aeval_X, aeval_X]
    exact mul_ne_zero hi hj
  let δ := Spec.map (CommRingCat.ofHom (evalAway ρ hx))
  have hi' : ρ (X i) ≠ 0 := (aeval_X (R := k) v i).trans_ne hi
  have hj' : ρ (X j) ≠ 0 := (aeval_X (R := k) v j).trans_ne hj
  have he1 : (evalAway ρ hx).comp (awayMap _ (X_mem k j) (show X i * X j = X i * X j from rfl)) =
      evalChart k v hi :=
    evalAway_comp_awayMap ρ hi' hx (X_mem k i) (X_mem k j) rfl
  have he2 : (evalAway ρ hx).comp (awayMap _ (X_mem k i) (mul_comm (X i) (X j))) =
      evalChart k v hj :=
    evalAway_comp_awayMap ρ hj' hx (X_mem k j) (X_mem k i) (mul_comm _ _)
  rw [projectivePoint, projectivePoint, ← he1, ← he2, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

theorem point_mem_standardOpen :
    ⊤ ≤ projectivePoint k v hi ⁻¹ᵁ (standardOpen k i).val := by
  intro y _
  change _ ∈ Proj.basicOpen (grading I k) (X i)
  rw [← Proj.opensRange_awayι _ _ (X_mem k i) zero_lt_one]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem pointEval_fromSpec {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    (φ : Γ(Y, U) ⟶ CommRingCat.of K) {γ : Spec (CommRingCat.of K) ⟶ Y}
    (h : ⊤ ≤ γ ⁻¹ᵁ U) (he : γ = Spec.map φ ≫ hU.fromSpec) : pointEval γ U h = φ.hom := by
  subst γ
  have hsa : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(Y, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  have htop : (Spec.map φ).appLE ⊤ ⊤ le_rfl = (Spec.map φ).appTop :=
    (Spec.map φ).appLE_eq_app (U := ⊤)
  rw [pointEval, ← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤
    hU.fromSpec_preimage_self.ge le_rfl, hsa, htop]
  rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

abbrev standardRingIso (k : Type) [Field k] (i : I) :=
  Proj.basicOpenIsoAway _ _ (X_mem k i) zero_lt_one

set_option backward.isDefEq.respectTransparency false in
theorem awayι_fac (i : I) :
    Spec.map (standardRingIso k i).hom ≫ Proj.awayι _ _ (X_mem k i) zero_lt_one =
      (standardOpen k i).property.fromSpec := by
  rw [← cancel_epi (standardOpen k i).property.isoSpec.hom,
    IsAffineOpen.isoSpec_hom_fromSpec, IsAffineOpen.isoSpec_hom, ← Category.assoc]
  change (Proj.basicOpenIsoSpec _ _ (X_mem k i) zero_lt_one).hom ≫ _ = _
  rw [Proj.awayι, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem pointEval_awayToSection (a : Away (grading I k) (X i)) :
    pointEval (projectivePoint k v hi) (standardOpen k i).val (point_mem_standardOpen k v hi)
      ((standardRingIso k i).hom a) =
    evalChart k v hi a := by
  let φ := CommRingCat.ofHom (evalChart k v hi)
  have hδ : projectivePoint k v hi =
      Spec.map ((standardRingIso k i).inv ≫ φ) ≫ (standardOpen k i).property.fromSpec := by
    rw [← awayι_fac, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id_assoc]
    rfl
  rw [pointEval_fromSpec (standardOpen k i).property _ _ hδ]
  exact congrArg (fun ψ => ψ.hom a) ((standardRingIso k i).hom_inv_id_assoc φ)

set_option backward.isDefEq.respectTransparency false in
theorem basicOpen_awayToSection (i j : I) :
    (Proj (grading I k)).basicOpen ((standardRingIso k i).hom
      (Away.isLocalizationElem (X_mem k i) (X_mem k j))) =
    (standardOpen k j).val ⊓ (standardOpen k i).val := by
  let hU := (standardOpen k i).property
  rw [← hU.fromSpec_image_basicOpen,
    ← SpecMap_preimage_basicOpen (standardRingIso k i).hom,
    ← Proj.awayι_preimage_basicOpen _ (X_mem k i) zero_lt_one (X_mem k j) zero_lt_one]
  change hU.fromSpec ''ᵁ ((Spec.map (standardRingIso k i).hom ≫
    Proj.awayι _ _ (X_mem k i) zero_lt_one) ⁻¹ᵁ (standardOpen k j).val) = _
  rw [awayι_fac]
  ext1
  change hU.fromSpec '' hU.fromSpec ⁻¹' ((standardOpen k j).val : Set _) = _
  rw [Set.image_preimage_eq_inter_range, hU.range_fromSpec]
  rfl

end ResolutionCharts
end

/-!
# The scheme-theoretic closure of a field-valued point

Pulling sections from an affine open of the target to the scheme-theoretic
image gives a surjection. On every such open containing the original point
the resulting ring embeds in its field of definition.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

section Image

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- Pull back a target affine along the closed immersion of the image. -/
def imageOpen (U : Y.affineOpens) : f.image.affineOpens :=
  ⟨f.imageι ⁻¹ᵁ U.val, U.property.preimage f.imageι⟩

theorem imageOpen_surjective (U : Y.affineOpens) :
    Function.Surjective (f.imageι.app U.val) :=
  f.ker.subschemeι_app_surjective U

set_option backward.isDefEq.respectTransparency false in
theorem image_isIntegral [QuasiCompact f] [IsIntegral X] : IsIntegral f.image := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_eq, isIrreducible_iff_closure,
      ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn
  · let U := fun i : Y.affineOpens => f.imageι ⁻¹ᵁ i.val
    have hU : iSup U = ⊤ := f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
    rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (f.image.openCoverOfIsOpenCover U hU)]
    intro i
    change AlgebraicGeometry.IsReduced (U i).toScheme
    have hR : _root_.IsReduced Γ(f.image, imageOpen f i) :=
      isReduced_of_injective (f.toImage.app (U i)).hom (f.toImage_app_injective i)
    have : AlgebraicGeometry.IsReduced (Spec Γ(f.image, imageOpen f i)) :=
      (affine_isReduced_iff _).mpr hR
    exact isReduced_of_isOpenImmersion (imageOpen f i).property.isoSpec.hom

end Image

variable {K : Type} [Field K] {Y : Scheme.{0}}
    (γ : Spec (CommRingCat.of K) ⟶ Y) (U : Y.affineOpens) (h : ⊤ ≤ γ ⁻¹ᵁ U.val)

theorem point_mem_imageOpen (h : ⊤ ≤ γ ⁻¹ᵁ U.val) :
    ⊤ ≤ γ.toImage ⁻¹ᵁ (imageOpen γ U).val := h

theorem pointEval_congr {δ : Spec (CommRingCat.of K) ⟶ Y}
    (he : γ = δ) {V : Y.Opens} {hγ : ⊤ ≤ γ ⁻¹ᵁ V} {hδ : ⊤ ≤ δ ⁻¹ᵁ V} :
    pointEval γ V hγ = pointEval δ V hδ := by subst δ; rfl

set_option backward.isDefEq.respectTransparency false in
theorem pointEval_comp {Z : Scheme.{0}} (f : Y ⟶ Z) (V : Z.Opens)
    (h : ⊤ ≤ γ ⁻¹ᵁ f ⁻¹ᵁ V) (a : Γ(Z, V)) :
    pointEval γ (f ⁻¹ᵁ V) h ((f.app V).hom a) = pointEval (γ ≫ f) V h a := by
  unfold pointEval
  rw [Scheme.Hom.comp_appLE]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem imageOpen_eval (a : Γ(Y,U)) :
    pointEval γ.toImage (imageOpen γ U).val (point_mem_imageOpen γ U h)
      ((γ.imageι.app U.val).hom a) = pointEval γ U.val h a := by
  change pointEval γ.toImage (γ.imageι ⁻¹ᵁ U.val) _ _ = _
  rw [pointEval_comp γ.toImage γ.imageι]
  exact congrArg (fun φ => φ a) (pointEval_congr _ γ.toImage_imageι)

theorem pointEval_injective {V : Y.Opens} (hV : ⊤ ≤ γ ⁻¹ᵁ V)
    (hinj : Function.Injective (γ.app V)) :
    Function.Injective (pointEval γ V hV) := by
  let e := (Spec (CommRingCat.of K)).presheaf.mapIso (eqToIso (top_unique hV).symm).op
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective.comp
    (e.commRingCatIsoToRingEquiv.injective.comp hinj)

theorem imageOpen_eval_injective [QuasiCompact γ] :
    Function.Injective
      (pointEval γ.toImage (imageOpen γ U).val (point_mem_imageOpen γ U h)) :=
  pointEval_injective γ.toImage _ (γ.toImage_app_injective U)

end ResolutionCharts
end

/-!
# Evaluation and presentation on a chart of the image

A presentation of the ambient chart followed by restriction gives a
presentation of the closed image. Evaluation there agrees with evaluation
at the original point, represented in the chosen ambient chart.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {Y : Scheme.{0}}

def valueOnImage (γ : Spec (CommRingCat.of K) ⟶ Y) (U : Y.affineOpens)
    (h : ⊤ ≤ γ ⁻¹ᵁ U.val) : Γ(γ.image,(imageOpen γ U).val) →+* K :=
  pointEval γ.toImage (imageOpen γ U).val (point_mem_imageOpen γ U h)

def mapToImage (γ : Spec (CommRingCat.of K) ⟶ Y) (U : Y.affineOpens)
    (R : CommRingCat.{0}) (f : R ⟶ Γ(Y,U.val)) :
    R →+* Γ(γ.image,(imageOpen γ U).val) :=
  (f ≫ γ.imageι.app U.val).hom

theorem valueOnImage_injective (γ : Spec (CommRingCat.of K) ⟶ Y) [QuasiCompact γ]
    (U : Y.affineOpens) (h : ⊤ ≤ γ ⁻¹ᵁ U.val) :
    Function.Injective (valueOnImage γ U h) :=
  imageOpen_eval_injective γ U h

theorem mapToImage_surjective (γ : Spec (CommRingCat.of K) ⟶ Y) (U : Y.affineOpens)
    (R : CommRingCat.{0}) (e : R ≅ Γ(Y,U.val)) :
    Function.Surjective (mapToImage γ U R e.hom) :=
  (imageOpen_surjective γ U).comp e.commRingCatIsoToRingEquiv.surjective

theorem imageOpen_eval_map (γ δ : Spec (CommRingCat.of K) ⟶ Y) (he : γ = δ)
    (U : Y.affineOpens) (hγ : ⊤ ≤ γ ⁻¹ᵁ U.val) (hδ : ⊤ ≤ δ ⁻¹ᵁ U.val)
    (R : CommRingCat.{0}) (f : R ⟶ Γ(Y,U.val)) (a : R) :
    valueOnImage γ U hγ (mapToImage γ U R f a) = pointEval δ U.val hδ (f a) := by
  subst δ
  exact imageOpen_eval γ U hγ (f a)

end ResolutionCharts
end

/-!
# The base field of projective space

For the usual grading of a polynomial ring the degree zero ring consists of
constants. We use this identification to equip projective space with its
proper morphism to the field and to check the field of definition of a point.
-/

noncomputable section
namespace ResolutionCharts

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

section BaseField
variable (I k : Type) [Field k]

/-- Constant polynomials as elements of the degree zero subring. -/
def constants : k →+* grading I k 0 where
  toFun a := ⟨C a, isHomogeneous_C I a⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' a b := Subtype.ext (map_mul C a b)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)

theorem constants_bijective : Function.Bijective (constants I k) := by
  constructor
  · intro a b h
    exact C_injective I k (congrArg Subtype.val h)
  · rintro ⟨p,hp⟩
    rw [grading, homogeneousSubmodule_zero, Submodule.mem_one] at hp
    obtain ⟨a, ha⟩ := hp
    exact ⟨a, Subtype.ext ha⟩

theorem polynomial_finite [Finite I] : Algebra.FiniteType (grading I k 0) (MvPolynomial I k) := by
  classical
  let s : Finset (MvPolynomial I k) := (Set.finite_range X).toFinset
  refine ⟨⟨s, ?_⟩⟩
  have hX (i : I) : X i ∈ Algebra.adjoin (grading I k 0) (s : Set (MvPolynomial I k)) :=
    Algebra.subset_adjoin (by simp [s])
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin _ _).algebraMap_mem (constants I k a)
  | add _ _ h h' => exact add_mem h h'
  | mul_X _ i h => exact mul_mem h (hX i)

/-- The structure morphism of projective space over `k`. -/
def projectiveBase : Proj (grading I k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (constants I k))

instance [Finite I] : IsProper (projectiveBase I k) := by
  have hfinite := polynomial_finite I k
  have hiso : IsIso (CommRingCat.ofHom (constants I k)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (constants_bijective I k)
  unfold projectiveBase
  infer_instance

end BaseField

variable {I k K : Type} [Field k] [Field K] [Algebra k K]

set_option backward.isDefEq.respectTransparency false in
theorem evalChart_fromZero (k : Type) [Field k] [Algebra k K] (v : I → K) {i : I}
    (hi : v i ≠ 0) (a : k) :
    evalChart k v hi (fromZeroRingHom _ _ (constants I k a)) = algebraMap k K a := by
  let ρ := (aeval (R := k) v).toRingHom
  have hi' : ρ (X i) ≠ 0 := (aeval_X (R := k) v i).trans_ne hi
  let L : Localization.Away (X i : MvPolynomial I k) →+* K :=
    IsLocalization.Away.lift _ hi'.isUnit
  change L (Localization.mk (C a) 1) = algebraMap k K a
  rw [Localization.mk_one_eq_algebraMap]
  rw [show L (algebraMap _ _ (C a)) = ρ (C a) from IsLocalization.Away.lift_eq _ hi'.isUnit _]
  exact aeval_C v a

theorem projectivePoint_base (k : Type) [Field k] [Algebra k K] (v : I → K) {i : I}
    (hi : v i ≠ 0) :
    projectivePoint k v hi ≫ projectiveBase I k =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [projectivePoint, projectiveBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact evalChart_fromZero k v hi a

section RingOfSections

variable {Y : Scheme.{0}} (γ : Spec (CommRingCat.of K) ⟶ Y)
  {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ γ ⁻¹ᵁ U)

theorem pointEval_spec (h : ⊤ ≤ γ ⁻¹ᵁ U) (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (pointEval γ U h)) ≫ hU.fromSpec = γ := by
  have hle : Set.range γ ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    exact h (Set.mem_univ x)
  let φ := Spec.preimage (IsOpenImmersion.lift hU.fromSpec γ hle)
  have hφ : γ = Spec.map φ ≫ hU.fromSpec := by
    rw [show Spec.map φ = _ from Spec.map_preimage _, IsOpenImmersion.lift_fac]
  rw [pointEval_fromSpec hU φ h hφ, CommRingCat.ofHom_hom]
  exact hφ.symm

theorem pointEval_over_base (h : ⊤ ≤ γ ⁻¹ᵁ U) (hU : IsAffineOpen U)
    (π : Y ⟶ Spec (CommRingCat.of k))
    (hγ : γ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    (pointEval γ U h).comp (Spec.preimage (hU.fromSpec ≫ π)).hom = algebraMap k K := by
  have he : Spec.preimage (hU.fromSpec ≫ π) ≫ CommRingCat.ofHom (pointEval γ U h) =
      CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, pointEval_spec, hγ]
  exact congrArg CommRingCat.Hom.hom he

end RingOfSections

end ResolutionCharts
end

/-!
# Smoothness on the distinguished affine chart

The equivalence of the affine chart ring with the given smooth algebra
respects the field of definition. This follows after evaluation in the
function field and thus needs no choice of local algebra structures.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

variable {k K A : Type} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] {Y : Scheme.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem smooth_chart_of_equiv [Algebra.Smooth k A]
    (γ : Spec (CommRingCat.of K) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
    (hγ : γ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (q : A →ₐ[k] K) (hq : Function.Injective q)
    {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ γ ⁻¹ᵁ U)
    (e : Γ(Y,U) ≃+* A) (he : ∀ r, q (e r) = pointEval γ U h r) :
    Smooth (hU.fromSpec ≫ π) := by
  let φ : CommRingCat.of A ⟶ Γ(Y,U) := CommRingCat.ofHom e.symm.toRingHom
  have hφ : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr e.symm.bijective
  have hspec : Spec.preimage (hU.fromSpec ≫ π) =
      CommRingCat.ofHom (algebraMap k A) ≫ φ := by
    ext a
    change (Spec.preimage (hU.fromSpec ≫ π)).hom a = e.symm (algebraMap k A a)
    apply e.injective
    rw [e.apply_symm_apply]
    apply hq
    rw [he, q.commutes]
    exact RingHom.congr_fun (pointEval_over_base γ h hU π hγ) a
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  rw [← Spec.map_preimage (hU.fromSpec ≫ π), hspec, Spec.map_comp]
  infer_instance

theorem le_smoothLocus_of_chart {U : Y.Opens} (hU : IsAffineOpen U)
    (π : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation π]
    (h : Smooth (hU.fromSpec ≫ π)) : U ≤ π.smoothLocus := by
  intro y hy
  obtain ⟨x,rfl⟩ := (show y ∈ Set.range hU.fromSpec from by rw [hU.range_fromSpec]; exact hy)
  change x ∈ hU.fromSpec ⁻¹ᵁ π.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

end ResolutionCharts
end

/-!
# Density of the complement of an effective Cartier divisor

Locally the defining function is a nonzerodivisor. Multiplying by it cannot
turn a nonempty principal open into the empty one, since a nilpotent product
would force the other factor to be nilpotent.
-/

noncomputable section
namespace ResolutionCharts

open AlgebraicGeometry CategoryTheory

variable {Y Z : Scheme.{0}}

theorem dense_compl_invertible (J : Y.IdealSheafData)
    (hinv : ∀ x : Y, ∃ U : Y.affineOpens, x ∈ U.val ∧
      ∃ f ∈ nonZeroDivisors Γ(Y,U), J.ideal U = Ideal.span {f}) :
    Dense ((J.support : Set Y)ᶜ) := by
  intro x
  rw [mem_closure_iff]
  intro O hO hx
  obtain ⟨U,hU,f,hf,hJ⟩ := hinv x
  obtain ⟨g,hg,hxg⟩ := U.property.exists_basicOpen_le
    (V := (⟨O,hO⟩ : Y.Opens)) ⟨x,hx⟩ hU
  by_contra h
  have he : Y.basicOpen (f*g) = ⊥ := by
    rw [Scheme.basicOpen_mul]
    apply eq_bot_iff.mpr
    intro z hz
    apply False.elim
    apply h
    refine ⟨z,hg hz.2,?_⟩
    intro hzs
    have hzU : z ∈ U.val := Y.basicOpen_le f hz.1
    have hzero := (Scheme.IdealSheafData.mem_support_iff_of_mem hzU).mp hzs
    rw [Scheme.mem_zeroLocus_iff] at hzero
    exact hzero f (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton f)) hz.1
  have hnil : IsNilpotent (f * g) := by
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff, ← U.property.fromSpec_preimage_basicOpen, he]
    rfl
  obtain ⟨n,hn⟩ := hnil
  rw [mul_pow] at hn
  have hgnil : IsNilpotent g :=
    ⟨n, (mem_nonZeroDivisors_iff_left.mp (pow_mem hf n)) _ hn⟩
  have hge : Y.basicOpen g = ⊥ := by
    rw [← U.property.fromSpec_image_basicOpen, (PrimeSpectrum.basicOpen_eq_bot_iff g).mpr hgnil]
    apply eq_bot_iff.mpr
    rintro _ ⟨z,hz,_⟩
    exact False.elim hz
  rw [hge] at hxg
  exact hxg

theorem irreducible_of_dense_restriction [IrreducibleSpace Y]
    (f : Z ⟶ Y) (U : Y.Opens) (hU : (U : Set Y).Nonempty) [IsIso (f ∣_ U)]
    (hd : Dense ((f ⁻¹ᵁ U : Z.Opens) : Set Z)) :
    IrreducibleSpace Z := by
  have : Nonempty U := hU.to_subtype
  have hY : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have hZ : IrreducibleSpace (f ⁻¹ᵁ U).toScheme :=
    (f ∣_ U).homeomorph.irreducibleSpace_iff.mpr hY
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set Z)
  rw [← hd.closure_eq, isIrreducible_iff_closure]
  exact isIrreducible_iff_irreducibleSpace.mpr hZ

end ResolutionCharts
end

/-!
# Standard affine opens of the projective image

The homogeneous tuple `v` defines a point of projective space over an extension
field. We take its scheme-theoretic image over the ground field. In a chart
with nonzero denominator the ring of functions on this image identifies with
the subalgebra generated by the normalized coordinates.
-/

noncomputable section
namespace ResolutionCharts

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace ProjectiveImage

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
variable (k) (v : I → K)
    {o : I} (ho : v o ≠ 0)

abbrev space := (projectivePoint k v ho).image

abbrev base : space k v ho ⟶ Spec (CommRingCat.of k) :=
  (projectivePoint k v ho).imageι ≫ projectiveBase I k

theorem proper [Finite I] : IsProper (base k v ho) := by
  unfold base
  infer_instance

theorem integral : IsIntegral (space k v ho) :=
  image_isIntegral (projectivePoint k v ho)

theorem over_base :
    (projectivePoint k v ho).toImage ≫ base k v ho =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [base, ← Category.assoc, Scheme.Hom.toImage_imageι, projectivePoint_base]

abbrev chart (i : I) : (space k v ho).affineOpens :=
  imageOpen (projectivePoint k v ho) (standardOpen k i)

theorem point_in {i : I} (hi : v i ≠ 0) :
    ⊤ ≤ projectivePoint k v ho ⁻¹ᵁ (standardOpen k i).val := by
  rw [projectivePoint_eq k v ho hi]
  exact point_mem_standardOpen k v hi

theorem imagePoint_in {i : I} (hi : v i ≠ 0) :
    ⊤ ≤ (projectivePoint k v ho).toImage ⁻¹ᵁ (chart k v ho i).val :=
  point_mem_imageOpen (projectivePoint k v ho) (standardOpen k i) (point_in k v ho hi)

abbrev evaluation {i : I} (hi : v i ≠ 0) :=
  valueOnImage (projectivePoint k v ho) (standardOpen k i) (point_in k v ho hi)

theorem evaluation_injective {i : I} (hi : v i ≠ 0) :
    Function.Injective (evaluation k v ho hi) :=
  valueOnImage_injective (projectivePoint k v ho) (standardOpen k i) (point_in k v ho hi)

abbrev chartMap (i : I) :=
  mapToImage (projectivePoint k v ho) (standardOpen k i)
    (CommRingCat.of (Away (grading I k) (X i))) (standardRingIso k i).hom

theorem chartMap_surjective (i : I) : Function.Surjective (chartMap k v ho i) :=
  mapToImage_surjective (projectivePoint k v ho) (standardOpen k i)
    (CommRingCat.of (Away (grading I k) (X i))) (standardRingIso k i)

end ProjectiveImage
end ResolutionCharts
end
