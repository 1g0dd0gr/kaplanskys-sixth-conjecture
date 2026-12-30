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

public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.Projective
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.StrictClosure
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# From transverse equations to analytic coordinates

Complete the differentials of the equations and normal functions by
linear forms vanishing at the point. The resulting Jacobian is invertible.
The inverse function theorem on the ambient affine space gives analytic
local coordinates on the common zero set.
-/

noncomputable section
namespace LeanK6.ProjectiveChart
open Topology Set
variable {I X : Type*} [Fintype I] [TopologicalSpace X]
    (f : C(X,{v:I→ℂ // v≠0}))

theorem closure_hermitian {M : I→I→ℂ} (m : M ∈ projectiveClosure f) (i k : I) :
    star (M i k) = M k i := by
  apply closure_minimal (t := {P : I→I→ℂ | star (P i k)=P k i}) ?_ ?_ m
  · rintro _ ⟨x,rfl⟩
    exact pi_hermitian _ _ _
  · have L : Continuous (fun P : I→I→ℂ => P i k) :=
      (continuous_apply k).comp (continuous_apply i)
    have R : Continuous (fun P : I→I→ℂ => P k i) :=
      (continuous_apply i).comp (continuous_apply k)
    exact isClosed_eq L.star R

theorem closure_pivot_minor {M : I→I→ℂ} (m : M ∈ projectiveClosure f) (i k : I) :
    M i k * M k i = M i i * M k k := by
  apply closure_minimal (t := {P : I→I→ℂ | P i k * P k i=P i i*P k k}) ?_ ?_ m
  · rintro _ ⟨x,rfl⟩
    change pi (f x) i k * pi (f x) k i = pi (f x) i i * pi (f x) k k
    simp only [pi_apply]
    rw [div_mul_div_comm,div_mul_div_comm]
    ring
  · have c (j l : I) : Continuous (fun P : I → I → ℂ => P j l) :=
      continuous_apply_apply j l
    exact isClosed_eq ((c i k).mul (c k i)) ((c i i).mul (c k k))

theorem closure_pivot_nonzero_iff {M : I→I→ℂ} (m : M ∈ projectiveClosure f)
    (i k : I) (hk : M k k ≠ 0) : M i k ≠ 0 ↔ M i i ≠ 0 := by
  have h : M i k * M k i ≠ 0 ↔ M i i ≠ 0 := by
    rw [closure_pivot_minor f m,mul_ne_zero_iff, and_iff_left hk]
  rw [←closure_hermitian f m i k,mul_ne_zero_iff,star_ne_zero, and_self] at h
  exact h

end LeanK6.ProjectiveChart
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder

open MvPolynomial
open scoped Classical Matrix BigOperators

variable {I E U K : Type} [Fintype I]

/-- The evaluated first-order row operator for a polynomial tuple, with
no size requirement on the target index set. -/
def rowDifferential (x : I → ℂ) (F : E → MvPolynomial I ℂ) : (I → ℂ) →ₗ[ℂ] (E → ℂ) :=
  (Matrix.of fun i j => eval x (pderiv j (F i))).mulVecLin

theorem rowDifferential_apply (x : I → ℂ) (F : E → MvPolynomial I ℂ) (v : I → ℂ) (j : E) :
    rowDifferential x F v j = ∑ i, eval x (pderiv i (F j)) * v i := rfl

end LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder
end

namespace LeanK6.SphereResolution

open Module

theorem supplement_surjective {I E : Type} [Fintype I] [Fintype E] (n : ℕ)
    (L : (I → ℂ) →ₗ[ℂ] (E → ℂ)) (onto : Function.Surjective L)
    (card : Fintype.card I = Fintype.card E + n) :
    ∃ b : Fin n → I → ℂ,
      Function.Bijective (fun x : I → ℂ => (L x, fun j : Fin n => ∑ i, b j i * x i)) := by
  have dim : finrank ℂ (LinearMap.ker L) = finrank ℂ (Fin n → ℂ) := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_pi, finrank_pi, card] at h
    rw [finrank_pi, Fintype.card_fin]
    exact Nat.add_left_cancel h
  let e := LinearEquiv.ofFinrankEq _ _ dim
  obtain ⟨M, hM⟩ := LinearMap.exists_extend e.toLinearMap
  have inj : Function.Injective (L.prod M) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have zero := LinearMap.mem_ker.mp hx
    let z : LinearMap.ker L := ⟨x, LinearMap.mem_ker.mpr (congrArg Prod.fst zero)⟩
    have hz : M z.val = e z := LinearMap.congr_fun hM z
    have ez : e z = 0 := hz.symm.trans (congrArg Prod.snd zero)
    have zz : z = 0 := e.injective (ez.trans (map_zero e).symm)
    change x = 0
    exact congrArg Subtype.val zz
  have size : finrank ℂ (I → ℂ) = finrank ℂ ((E → ℂ) × (Fin n → ℂ)) := by
    rw [finrank_prod, finrank_pi, finrank_pi, finrank_pi, Fintype.card_fin, card]
  have bij : Function.Bijective (L.prod M) :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mp inj⟩
  have coords (x : I → ℂ) (j : Fin n) :
      (∑ i, M (Pi.basisFun ℂ I i) j * x i) = M x j := by
    have h := congrArg (fun y => M y j) ((Pi.basisFun ℂ I).sum_repr x)
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.basisFun_repr, mul_comm] using h
  refine ⟨fun j i => M (Pi.basisFun ℂ I i) j, ?_⟩
  simp_rw [coords]
  exact bij

end LeanK6.SphereResolution

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder

open MvPolynomial
open scoped Classical BigOperators

/-- Every complex matrix of tangent rows is realized by linear polynomial
rows vanishing at the specified point. -/
theorem centered_tangent_rows {I : Type} [Fintype I]
    (x : I → ℂ) (n : ℕ) (b : Fin n → I → ℂ) :
    ∃ T : Fin n → MvPolynomial I ℂ, (∀ j, eval x (T j) = 0) ∧
      ∀ v j, rowDifferential x T v j = ∑ i, b j i * v i := by
  let T (j : Fin n) : MvPolynomial I ℂ := ∑ i, C (b j i) * (X i - C (x i))
  have derivative (j : Fin n) (i : I) : pderiv i (T j) = C (b j i) := by
    dsimp only [T]
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [pderiv_C_mul, map_sub, pderiv_X_self, pderiv_C, sub_zero, mul_one]
    · intro k _ different
      simp only [pderiv_C_mul, map_sub, pderiv_X_of_ne different, pderiv_C, sub_zero, mul_zero]
  refine ⟨T, ?_, ?_⟩
  · intro j
    simp [T, map_sum]
  · intro v j
    simp only [rowDifferential_apply, derivative, eval_C]

end LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder

noncomputable section

namespace LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder

open MvPolynomial
open scoped BigOperators

/-- The three blocks of a bijective polynomial row differential give the continuous linear
Jacobian required by the patch. -/
theorem continuousJacobian_of_rowDifferential {I : Type} [Fintype I]
    {m r c : ℕ} (x : I → ℂ) (F : Fin r → MvPolynomial I ℂ)
    (B : Fin c → MvPolynomial I ℂ) (T : Fin (m-c) → MvPolynomial I ℂ)
    (bij : Function.Bijective (rowDifferential x (Sum.elim F (Sum.elim B T)))) :
    ∃ jacobian : (I → ℂ) ≃L[ℂ] ((Fin r → ℂ) × ((Fin c → ℂ) × (Fin (m-c) → ℂ))),
      (∀ v i, (jacobian v).1 i = ∑ j, v j * eval x (pderiv j (F i))) ∧
      (∀ v i, (jacobian v).2.1 i = ∑ j, v j * eval x (pderiv j (B i))) ∧
      (∀ v i, (jacobian v).2.2 i = ∑ j, v j * eval x (pderiv j (T i))) := by
  let f := rowDifferential x (Sum.elim F (Sum.elim B T))
  let A := LinearEquiv.ofBijective f bij
  let R := LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c ⊕ Fin (m-c)) ℂ ℂ
  let N := (LinearEquiv.refl ℂ (Fin r → ℂ)).prodCongr
    (LinearEquiv.sumArrowLequivProdArrow (Fin c) (Fin (m-c)) ℂ ℂ)
  let jacobian := ((A.trans R).trans N).toContinuousLinearEquiv
  refine ⟨jacobian,?_,?_,?_⟩
  · intro v i
    change rowDifferential x (Sum.elim F (Sum.elim B T)) v (Sum.inl i) = _
    rw [rowDifferential_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · intro v i
    change rowDifferential x (Sum.elim F (Sum.elim B T)) v (Sum.inr (Sum.inl i)) = _
    rw [rowDifferential_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · intro v i
    change rowDifferential x (Sum.elim F (Sum.elim B T)) v (Sum.inr (Sum.inr i)) = _
    rw [rowDifferential_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

end LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder
end

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem

open LeanK6.ProjectiveChart LeanK6.SphereResolution MvPolynomial Set
open LeanK6.PeriodMaps.Sphere.Geo.SNC.MarkedOrder
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 3800

theorem supplement_polynomial_rows {I:Type} [Fintype I]
    (x:I→ℂ) (r c m:ℕ) (bound:c≤m) (card:Fintype.card I=r+m)
    (F:Fin r→MvPolynomial I ℂ) (N:Fin c→MvPolynomial I ℂ)
    (onto:Function.Surjective (rowDifferential x (Sum.elim F N))) :
    ∃T:Fin (m-c)→MvPolynomial I ℂ, (∀j,eval x (T j)=0) ∧
      Function.Bijective (rowDifferential x (Sum.elim F (Sum.elim N T))) := by
  obtain ⟨b,inj,surj⟩ := supplement_surjective (m-c) (rowDifferential x (Sum.elim F N))
    onto (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  obtain ⟨T,zero,read⟩ := centered_tangent_rows x (m-c) b
  let P := rowDifferential x (Sum.elim F (Sum.elim N T))
  have first (v:I→ℂ) (j:Fin r) : P v (.inl j) =
      rowDifferential x (Sum.elim F N) v (.inl j) := rfl
  have second (v:I→ℂ) (j:Fin c) : P v (.inr (.inl j)) =
      rowDifferential x (Sum.elim F N) v (.inr j) := rfl
  have third (v:I→ℂ) (j:Fin (m-c)) : P v (.inr (.inr j)) = ∑ i,b j i*v i := read v j
  refine ⟨T,zero,?_,?_⟩
  · intro v w eq
    change P v=P w at eq
    apply inj
    refine Prod.ext ?_ ?_
    · funext j
      rcases j with a|a
      · exact (first v a).symm.trans ((congrFun eq _).trans (first w a))
      · exact (second v a).symm.trans ((congrFun eq _).trans (second w a))
    · funext j
      exact (third v j).symm.trans ((congrFun eq _).trans (third w j))
  · intro z
    let y : (Fin r⊕Fin c)→ℂ := Sum.elim (fun j=>z (.inl j)) (fun j=>z (.inr (.inl j)))
    obtain ⟨v,h⟩ := surj (y,fun j=>z (.inr (.inr j)))
    refine ⟨v,?_⟩
    change P v=z
    funext j
    rcases j with a|a|a
    · exact (first v a).trans (congrFun (congrArg Prod.fst h) (.inl a))
    · exact (second v a).trans (congrFun (congrArg Prod.fst h) (.inr a))
    · exact (third v a).trans (congrFun (congrArg Prod.snd h) a)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.LinearSystem
end

open Filter
open scoped Topology

namespace LeanK6.SphereSlice

/-- Coordinates on an open set give an open embedding when the inverse identities
hold on the chosen domain and on the part of the open set mapping into it. -/
private theorem openEmbedding_of_coordinates
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {V : Set Y} {f : B → Y} {g : Y → X}
    (hB : IsOpen B) (hV : IsOpen V) (hf : Continuous f) (hg : Continuous g)
    (hmem : ∀ z, f z ∈ V) (hleft : ∀ z : B, g (f z) = z.val)
    (hright : ∀ y ∈ V, ∀ h : g y ∈ B, f ⟨g y, h⟩ = y) :
    Topology.IsOpenEmbedding f := by
  have hgf : g ∘ f = (Subtype.val : B → X) := funext hleft
  have hrange : Set.range f = V ∩ g ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨hmem z, ?_⟩
      change g (f z) ∈ B
      rw [hleft]
      exact z.property
    · rintro ⟨hy, hyB⟩
      exact ⟨⟨g y, hyB⟩, hright y hy hyB⟩
  refine ⟨Topology.IsEmbedding.of_comp hf hg ?_, ?_⟩
  · rw [hgf]
    exact Topology.IsEmbedding.subtypeVal
  · rw [hrange]
    exact hV.inter (hB.preimage hg)

variable {I : Type} [Fintype I] {e c t : ℕ}

local notation "E" => (I → ℂ)
local notation "D" => (Fin e → ℂ)
local notation "Z" => ((Fin c → ℂ) × (Fin t → ℂ))

/-- Rescale the inverse chart on the zero first-coordinate slice to a unit ball.
The chart is analytic at every point of this ball and its image is open in the
subspace of U cut out by the first coordinate of F. -/
theorem inverse_patch (F : E → D × Z) (x : E) (U : Set E)
    (o : IsOpen U) (u : x ∈ U) (h : F x = 0) (a : ∀ y : E, AnalyticAt ℂ F y)
    (l : E ≃L[ℂ] (D × Z)) (d : HasStrictFDerivAt F (l : E →L[ℂ] (D × Z)) x) :
    ∃ r : ℝ, 0 < r ∧ ∃ s : Z → E, s 0 = x ∧
      (∀ z ∈ Metric.ball (0 : Z) 1,
        s z ∈ U ∧ F (s z) = (0, (r : ℂ) • z) ∧ AnalyticAt ℂ s z) ∧
      ∃ f : (Metric.ball (0 : Z) 1) → {y : E // y ∈ U ∧ (F y).1 = 0},
        Topology.IsOpenEmbedding f ∧ ∀ z, (f z).val = s z.val := by
  let p := d.toOpenPartialHomeomorph F
  have hx : x ∈ p.source := d.mem_toOpenPartialHomeomorph_source
  have h0 : p x = 0 := h
  have hsymm : p.symm 0 = x := by rw [← h0, p.left_inv hx]
  have ht : (0 : D × Z) ∈ p.target := by
    rw [← h0]
    exact p.map_source hx
  have ha : AnalyticAt ℂ p.symm 0 := by
    rw [← h0]
    exact p.analyticAt_symm' (i := l) hx (a x) d.hasFDerivAt.fderiv
  -- Keep the inverse inside U and analytic on the whole chosen neighborhood.
  have hall : ∀ᶠ y in 𝓝 (0 : D × Z),
      y ∈ p.target ∧ p.symm y ∈ U ∧ AnalyticAt ℂ p.symm y := by
    have hu : U ∈ 𝓝 (p.symm 0) := by
      rw [hsymm]
      exact o.mem_nhds u
    filter_upwards [p.open_target.mem_nhds ht, ha.continuousAt.preimage_mem_nhds hu,
      ha.eventually_analyticAt] with y hyt hyu hya
    exact ⟨hyt, hyu, hya⟩
  have hincl : Continuous (fun w : Z => ((0 : D), w)) :=
    continuous_const.prodMk continuous_id
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hincl.tendsto (0 : Z)).eventually hall)
  let j : Z → D × Z := fun z => (0, (r : ℂ) • z)
  let s : Z → E := p.symm ∘ j
  have hs0 : s 0 = x := by
    change p.symm (0, (r : ℂ) • (0 : Z)) = x
    rw [smul_zero, Prod.mk_zero_zero, hsymm]
  have hpatch (z : Z) (hz : z ∈ Metric.ball (0 : Z) 1) :
      (s z ∈ U ∧ F (s z) = j z ∧ AnalyticAt ℂ s z) ∧ s z ∈ p.source := by
    have hdist : dist ((r : ℂ) • z) 0 < r := by
      rw [dist_zero_right, norm_smul, Complex.norm_of_nonneg hr.le]
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact mul_lt_of_lt_one_right hr hz
    obtain ⟨hjt, hju, hja⟩ := hball hdist
    change AnalyticAt ℂ p.symm (j z) at hja
    have hj : AnalyticAt ℂ j z :=
      analyticAt_const.prod (analyticAt_const.fun_smul analyticAt_id)
    exact ⟨⟨hju, p.right_inv hjt, hja.comp hj⟩, p.map_target hjt⟩
  refine ⟨r, hr, s, hs0, fun z hz => (hpatch z hz).1, ?_⟩
  -- Use the rescaled second coordinate as the continuous inverse on the slice.
  let B := Metric.ball (0 : Z) 1
  let Y := {y : E // y ∈ U ∧ (F y).1 = 0}
  have hval (z : B) : s z.val ∈ U ∧ (F (s z.val)).1 = 0 := by
    have hs := (hpatch z.val z.property).1
    exact ⟨hs.1, congrArg Prod.fst hs.2.1⟩
  let f : B → Y := fun z => ⟨s z.val, hval z⟩
  refine ⟨f, ?_, fun z => rfl⟩
  have hsc : ContinuousOn s B := fun z hz =>
    (hpatch z hz).1.2.2.continuousAt.continuousWithinAt
  have hf : Continuous f := hsc.domRestrict.subtype_mk hval
  let g : Y → Z := fun y => (r : ℂ)⁻¹ • (F y.val).2
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun y => (a y).continuousAt
  have hg : Continuous g := by
    have hf₂ : Continuous (fun y : Y => (F y.val).2) :=
      (hfc.comp continuous_subtypeVal).snd
    exact hf₂.const_smul (r : ℂ)⁻¹
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine openEmbedding_of_coordinates (V := (Subtype.val : Y → E) ⁻¹' p.source)
    Metric.isOpen_ball (p.open_source.preimage continuous_subtypeVal) hf hg
    (fun z => (hpatch z.val z.property).2) ?_ ?_
  · intro z
    change (r : ℂ)⁻¹ • (F (s z.val)).2 = z.val
    rw [(hpatch z.val z.property).1.2.1]
    exact inv_smul_smul₀ hr0 _
  · intro y hy hyB
    apply Subtype.ext
    change p.symm (0, (r : ℂ) • (r : ℂ)⁻¹ • (F y.val).2) = y.val
    have hFy : ((0 : D), (F y.val).2) = F y.val := Prod.ext y.property.2.symm rfl
    rw [smul_inv_smul₀ hr0, hFy]
    exact p.left_inv hy

end LeanK6.SphereSlice
