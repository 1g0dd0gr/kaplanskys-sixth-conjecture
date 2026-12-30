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

public import LeanK6.Rigidity.HarmonicForms.Pullback
public import LeanK6.Rigidity.HarmonicForms.DoubleChart
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

set_option autoImplicit false

/-! §4.1. The product of two Kähler manifolds with proper cocompact
actions, and the slices, which are holomorphic. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Split
variable (G₁ G₂ : Type) [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [FiniteDimensional ℂ G₂]

/-- The orthogonal sum of two spaces. -/
abbrev Two : Type := WithLp 2 (G₁ × G₂)

def pr₁ : Two G₁ G₂ →L[ℂ] G₁ := WithLp.fstL 2 ℂ G₁ G₂
def pr₂ : Two G₁ G₂ →L[ℂ] G₂ := WithLp.sndL 2 ℂ G₁ G₂
def in₁ : G₁ →L[ℂ] Two G₁ G₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ G₁ G₂).symm : (G₁ × G₂) →L[ℂ] Two G₁ G₂).comp
    (ContinuousLinearMap.inl ℂ G₁ G₂)
def in₂ : G₂ →L[ℂ] Two G₁ G₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ G₁ G₂).symm : (G₁ × G₂) →L[ℂ] Two G₁ G₂).comp
    (ContinuousLinearMap.inr ℂ G₁ G₂)

variable {G₁ G₂}

theorem pr₁_in₁ (x : G₁) : pr₁ G₁ G₂ (in₁ G₁ G₂ x) = x := rfl
theorem pr₂_in₁ (x : G₁) : pr₂ G₁ G₂ (in₁ G₁ G₂ x) = 0 := rfl
theorem pr₁_in₂ (x : G₂) : pr₁ G₁ G₂ (in₂ G₁ G₂ x) = 0 := rfl
theorem pr₂_in₂ (x : G₂) : pr₂ G₁ G₂ (in₂ G₁ G₂ x) = x := rfl

theorem two_ext {z w : Two G₁ G₂} (h₁ : pr₁ G₁ G₂ z = pr₁ G₁ G₂ w)
    (h₂ : pr₂ G₁ G₂ z = pr₂ G₁ G₂ w) : z = w :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ G₁ G₂).injective (Prod.ext h₁ h₂)

theorem pr₁_sum (x : G₁) (y : G₂) : pr₁ G₁ G₂ (in₁ G₁ G₂ x+in₂ G₁ G₂ y) = x := by
  rw [map_add,pr₁_in₁,pr₁_in₂,add_zero]
theorem pr₂_sum (x : G₁) (y : G₂) : pr₂ G₁ G₂ (in₁ G₁ G₂ x+in₂ G₁ G₂ y) = y := by
  rw [map_add,pr₂_in₁,pr₂_in₂,zero_add]

theorem two_split (z : Two G₁ G₂) : in₁ G₁ G₂ (pr₁ G₁ G₂ z)+in₂ G₁ G₂ (pr₂ G₁ G₂ z) = z :=
  two_ext (pr₁_sum _ _) (pr₂_sum _ _)

theorem two_inner (z w : Two G₁ G₂) : inner ℂ z w =
    inner ℂ (pr₁ G₁ G₂ z) (pr₁ G₁ G₂ w)+inner ℂ (pr₂ G₁ G₂ z) (pr₂ G₁ G₂ w) := rfl

theorem pr₁_le (z : Two G₁ G₂) : ‖pr₁ G₁ G₂ z‖ ≤ ‖z‖ := WithLp.norm_fst_le _ _
theorem pr₂_le (z : Two G₁ G₂) : ‖pr₂ G₁ G₂ z‖ ≤ ‖z‖ := WithLp.norm_snd_le _ _

/-- Block diagonal operators. -/
def diag (A : G₁ →L[ℂ] G₁) (B : G₂ →L[ℂ] G₂) : Two G₁ G₂ →L[ℂ] Two G₁ G₂ :=
  (in₁ G₁ G₂).comp (A.comp (pr₁ G₁ G₂))+(in₂ G₁ G₂).comp (B.comp (pr₂ G₁ G₂))

/-- Conjugation by two fixed maps, over the real numbers. -/
def sandwich {G G' : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] (S : G →L[ℂ] G') (T : G' →L[ℂ] G) :
    (G →L[ℂ] G) →L[ℝ] (G' →L[ℂ] G') :=
  LinearMap.mkContinuous
    { toFun := fun A => S.comp (A.comp T)
      map_add' := fun A B => ContinuousLinearMap.ext fun x => map_add S (A (T x)) (B (T x))
      map_smul' := fun r A => ContinuousLinearMap.ext fun x => by
        change S (r • A (T x)) = r • S (A (T x))
        rw [← Complex.coe_smul,map_smul,Complex.coe_smul] } (‖S‖*‖T‖) fun A => by
    change ‖S.comp (A.comp T)‖ ≤ _
    calc ‖S.comp (A.comp T)‖ ≤ ‖S‖*‖A.comp T‖ := S.opNorm_comp_le _
      _ ≤ ‖S‖*(‖A‖*‖T‖) := mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _)
      _ = _ := by ring

theorem diag_eq (A : G₁ →L[ℂ] G₁) (B : G₂ →L[ℂ] G₂) : diag A B =
    sandwich (in₁ G₁ G₂) (pr₁ G₁ G₂) A+sandwich (in₂ G₁ G₂) (pr₂ G₁ G₂) B := rfl

variable (A A' : G₁ →L[ℂ] G₁) (B B' : G₂ →L[ℂ] G₂)

theorem diag_apply (z : Two G₁ G₂) : diag A B z =
    in₁ G₁ G₂ (A (pr₁ G₁ G₂ z))+in₂ G₁ G₂ (B (pr₂ G₁ G₂ z)) := rfl

theorem pr₁_diag (z : Two G₁ G₂) : pr₁ G₁ G₂ (diag A B z) = A (pr₁ G₁ G₂ z) := pr₁_sum _ _
theorem pr₂_diag (z : Two G₁ G₂) : pr₂ G₁ G₂ (diag A B z) = B (pr₂ G₁ G₂ z) := pr₂_sum _ _

theorem diag_one : diag (1 : G₁ →L[ℂ] G₁) (1 : G₂ →L[ℂ] G₂) = 1 := ContinuousLinearMap.ext fun z => two_split z

theorem diag_comp : (diag A B).comp (diag A' B') =
    diag (A.comp A') (B.comp B') := ContinuousLinearMap.ext fun z => by
  change diag A B (diag A' B' z) = _
  rw [diag_apply,pr₁_diag,pr₂_diag]; rfl

theorem diag_adjoint : ContinuousLinearMap.adjoint (diag A B) =
    diag (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun z w => ?_).symm
  rw [two_inner,two_inner,pr₁_diag,pr₂_diag,pr₁_diag,pr₂_diag,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
end Split

namespace ClosedHermitianForm
variable {Γ X Γ' X' : Type} [Group Γ] [MulAction Γ X] [Group Γ'] [MulAction Γ' X']
  (K : ClosedHermitianForm Γ X) (K' : ClosedHermitianForm Γ' X')

/-- The chart of a product. -/
def pairC (p : X × X') (z : Two K.E K'.E) : X × X' :=
  (K.c p.1 (pr₁ K.E K'.E z),K'.c p.2 (pr₂ K.E K'.E z))

/-- The inverse metric of a product. -/
def pairA (p : X × X') (z : Two K.E K'.E) : Two K.E K'.E →L[ℂ] Two K.E K'.E :=
  diag (K.a p.1 (pr₁ K.E K'.E z)) (K'.a p.2 (pr₂ K.E K'.E z))

variable {K K'} in
theorem pair_mem {p : X × X'} {z : Two K.E K'.E} (hz : z ∈ ball (0 : Two K.E K'.E)
    (min (K.r p.1) (K'.r p.2))) : pr₁ K.E K'.E z ∈ ball (0 : K.E) (K.r p.1) ∧
      pr₂ K.E K'.E z ∈ ball (0 : K'.E) (K'.r p.2) := by
  rw [mem_ball_zero_iff] at hz
  exact ⟨mem_ball_zero_iff.mpr ((pr₁_le z).trans_lt (hz.trans_le (min_le_left _ _))),
    mem_ball_zero_iff.mpr ((pr₂_le z).trans_lt (hz.trans_le (min_le_right _ _)))⟩

theorem pairA_smooth (p : X × X') :
    ContDiffOn ℝ ∞ (pairA K K' p) (ball 0 (min (K.r p.1) (K'.r p.2))) := by
  have h₁ : ContDiffOn ℝ ∞ (fun z => K.a p.1 (pr₁ K.E K'.E z)) (ball 0 (min (K.r p.1) (K'.r p.2))) :=
    (K.smooth p.1).comp ((pr₁ K.E K'.E).contDiff.restrict_scalars ℝ).contDiffOn
      fun z hz => (pair_mem hz).1
  have h₂ : ContDiffOn ℝ ∞ (fun z => K'.a p.2 (pr₂ K.E K'.E z)) (ball 0 (min (K.r p.1) (K'.r p.2))) :=
    (K'.smooth p.2).comp ((pr₂ K.E K'.E).contDiff.restrict_scalars ℝ).contDiffOn
      fun z hz => (pair_mem hz).2
  exact ((sandwich (in₁ K.E K'.E) (pr₁ K.E K'.E)).contDiff.comp_contDiffOn h₁).add
    ((sandwich (in₂ K.E K'.E) (pr₂ K.E K'.E)).contDiff.comp_contDiffOn h₂)

theorem pairA_flat (p : X × X') : fderiv ℝ (pairA K K' p) 0 = 0 := by
  have d₁ : HasFDerivAt (fun z => K.a p.1 (pr₁ K.E K'.E z))
      (0 : Two K.E K'.E →L[ℝ] (K.E →L[ℂ] K.E)) 0 := by
    have h : HasFDerivAt (K.a p.1) (0 : K.E →L[ℝ] (K.E →L[ℂ] K.E)) (pr₁ K.E K'.E 0) := by
      rw [map_zero,← K.flat p.1]
      exact (((K.smooth p.1).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (K.pos _)))
        ).differentiableAt (by simp)).hasFDerivAt
    exact (h.comp 0 ((pr₁ K.E K'.E).restrictScalars ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
  have d₂ : HasFDerivAt (fun z => K'.a p.2 (pr₂ K.E K'.E z))
      (0 : Two K.E K'.E →L[ℝ] (K'.E →L[ℂ] K'.E)) 0 := by
    have h : HasFDerivAt (K'.a p.2) (0 : K'.E →L[ℝ] (K'.E →L[ℂ] K'.E)) (pr₂ K.E K'.E 0) := by
      rw [map_zero,← K'.flat p.2]
      exact (((K'.smooth p.2).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (K'.pos _)))
        ).differentiableAt (by simp)).hasFDerivAt
    exact (h.comp 0 ((pr₂ K.E K'.E).restrictScalars ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
  have d := ((sandwich (in₁ K.E K'.E) (pr₁ K.E K'.E)).hasFDerivAt.comp (0 : Two K.E K'.E) d₁).add
    ((sandwich (in₂ K.E K'.E) (pr₂ K.E K'.E)).hasFDerivAt.comp (0 : Two K.E K'.E) d₂)
  rw [ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero,add_zero] at d
  exact d.fderiv

variable [MulAction (Γ × Γ') (X × X')] (act : ∀ (g : Γ × Γ') (x : X × X'),
  g • x = (g.1 • x.1,g.2 • x.2))

include act in
theorem pair_change (p q : X × X') (g : Γ × Γ')
    (x : Two K.E K'.E) (hx : x ∈ ball (0 : Two K.E K'.E) (min (K.r p.1) (K'.r p.2)))
    (y : Two K.E K'.E) (hy : y ∈ ball (0 : Two K.E K'.E) (min (K.r q.1) (K'.r q.2)))
    (h : pairC K K' q y = g • pairC K K' p x) :
    ∃ (φ : Two K.E K'.E → Two K.E K'.E) (N : Set (Two K.E K'.E)), IsOpen N ∧ y ∈ N ∧
      N ⊆ ball 0 (min (K.r q.1) (K'.r q.2)) ∧ φ y = x ∧ ContDiffOn ℂ ∞ φ N ∧
        MapsTo φ N (ball 0 (min (K.r p.1) (K'.r p.2))) ∧
          (∀ z ∈ N, pairC K K' q z = g • pairC K K' p (φ z)) ∧
            ∀ z ∈ N, pairA K K' p (φ z) = (fderiv ℂ φ z).comp
              ((pairA K K' q z).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z))) := by
  rw [act] at h
  obtain ⟨φ₁,N₁,o₁,y₁,-,e₁,s₁,m₁,c₁,l₁⟩ := K.change p.1 q.1 g.1 _ (pair_mem hx).1 _ (pair_mem hy).1
    (congrArg Prod.fst h)
  obtain ⟨φ₂,N₂,o₂,y₂,-,e₂,s₂,m₂,c₂,l₂⟩ := K'.change p.2 q.2 g.2 _ (pair_mem hx).2 _ (pair_mem hy).2
    (congrArg Prod.snd h)
  let φ : Two K.E K'.E → Two K.E K'.E := fun z =>
    in₁ K.E K'.E (φ₁ (pr₁ K.E K'.E z))+in₂ K.E K'.E (φ₂ (pr₂ K.E K'.E z))
  let N₀ : Set (Two K.E K'.E) := (pr₁ K.E K'.E ⁻¹' N₁ ∩ pr₂ K.E K'.E ⁻¹' N₂) ∩
    ball 0 (min (K.r q.1) (K'.r q.2))
  have o₀ : IsOpen N₀ := ((o₁.preimage (pr₁ K.E K'.E).continuous).inter
    (o₂.preimage (pr₂ K.E K'.E).continuous)).inter isOpen_ball
  have sφ : ContDiffOn ℂ ∞ φ N₀ :=
    ((in₁ K.E K'.E).contDiff.comp_contDiffOn (s₁.comp (pr₁ K.E K'.E).contDiff.contDiffOn
      fun z (hz : z ∈ N₀) => hz.1.1)).add ((in₂ K.E K'.E).contDiff.comp_contDiffOn
        (s₂.comp (pr₂ K.E K'.E).contDiff.contDiffOn fun z (hz : z ∈ N₀) => hz.1.2))
  have φy : φ y = x := by
    change in₁ K.E K'.E (φ₁ (pr₁ K.E K'.E y))+in₂ K.E K'.E (φ₂ (pr₂ K.E K'.E y)) = x
    rw [e₁,e₂,two_split]
  refine ⟨φ,N₀ ∩ φ ⁻¹' ball 0 (min (K.r p.1) (K'.r p.2)),
    sφ.continuousOn.isOpen_inter_preimage o₀ isOpen_ball,⟨⟨⟨y₁,y₂⟩,hy⟩,?_⟩,
    fun z hz => hz.1.2,φy,sφ.mono inter_subset_left,fun z hz => hz.2,fun z hz => ?_,fun z hz => ?_⟩
  · change φ y ∈ ball 0 (min (K.r p.1) (K'.r p.2))
    rw [φy]; exact hx
  · rw [act]
    refine Prod.ext ?_ ?_
    · change K.c q.1 (pr₁ K.E K'.E z) = g.1 • K.c p.1 (pr₁ K.E K'.E (φ z))
      rw [pr₁_sum]; exact c₁ _ hz.1.1.1
    · change K'.c q.2 (pr₂ K.E K'.E z) = g.2 • K'.c p.2 (pr₂ K.E K'.E (φ z))
      rw [pr₂_sum]; exact c₂ _ hz.1.1.2
  · have d₁ : HasFDerivAt φ₁ (fderiv ℂ φ₁ (pr₁ K.E K'.E z)) (pr₁ K.E K'.E z) :=
      ((s₁.contDiffAt (o₁.mem_nhds hz.1.1.1)).differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt φ₂ (fderiv ℂ φ₂ (pr₂ K.E K'.E z)) (pr₂ K.E K'.E z) :=
      ((s₂.contDiffAt (o₂.mem_nhds hz.1.1.2)).differentiableAt (by simp)).hasFDerivAt
    have d : fderiv ℂ φ z = diag (fderiv ℂ φ₁ (pr₁ K.E K'.E z)) (fderiv ℂ φ₂ (pr₂ K.E K'.E z)) :=
      (((in₁ K.E K'.E).hasFDerivAt.comp z (d₁.comp z (pr₁ K.E K'.E).hasFDerivAt)).add
        ((in₂ K.E K'.E).hasFDerivAt.comp z (d₂.comp z (pr₂ K.E K'.E).hasFDerivAt))).fderiv
    rw [d,diag_adjoint,pairA,pairA,diag_comp,diag_comp,← l₁ _ hz.1.1.1,← l₂ _ hz.1.1.2]
    change diag (K.a p.1 (pr₁ K.E K'.E (φ z))) (K'.a p.2 (pr₂ K.E K'.E (φ z))) = _
    rw [pr₁_sum,pr₂_sum]

/-- Images of open sets in the chart of a product. -/
theorem pair_image (p : X × X') (U : Set (Two K.E K'.E))
    (hU : U ⊆ ball 0 (min (K.r p.1) (K'.r p.2))) (oU : IsOpen U) :
    letI := K.top; letI := K'.top; IsOpen (pairC K K' p '' U) := by
  let _ := K.top
  let _ := K'.top
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  have o : IsOpen {w : K.E × K'.E | in₁ K.E K'.E w.1+in₂ K.E K'.E w.2 ∈ U} :=
    oU.preimage (((in₁ K.E K'.E).continuous.comp continuous_fst).add
      ((in₂ K.E K'.E).continuous.comp continuous_snd))
  obtain ⟨V₁,V₂,o₁,o₂,z₁,z₂,sub⟩ := isOpen_prod_iff.mp o (pr₁ K.E K'.E z) (pr₂ K.E K'.E z) (by
    change in₁ K.E K'.E (pr₁ K.E K'.E z)+in₂ K.E K'.E (pr₂ K.E K'.E z) ∈ U
    rw [two_split]; exact hz)
  have m := pair_mem (hU hz)
  have O₁ := K.image p.1 (V₁ ∩ ball 0 (K.r p.1)) inter_subset_right (o₁.inter isOpen_ball)
  have O₂ := K'.image p.2 (V₂ ∩ ball 0 (K'.r p.2)) inter_subset_right (o₂.inter isOpen_ball)
  refine mem_of_superset ((O₁.prod O₂).mem_nhds
    ⟨⟨_,⟨z₁,m.1⟩,rfl⟩,⟨_,⟨z₂,m.2⟩,rfl⟩⟩) ?_
  rintro ⟨_,_⟩ ⟨⟨a,⟨ha,-⟩,rfl⟩,⟨b,⟨hb,-⟩,rfl⟩⟩
  refine ⟨in₁ K.E K'.E a+in₂ K.E K'.E b,sub (show (a,b) ∈ V₁ ×ˢ V₂ from ⟨ha,hb⟩),?_⟩
  rw [pairC,pr₁_sum,pr₂_sum]

/-- The product of two Kähler manifolds. -/
def prod : ClosedHermitianForm (Γ × Γ') (X × X') :=
  letI := K.top
  letI := K'.top
  haveI := K.t2
  haveI := K'.t2
  haveI := K.conn
  haveI := K'.conn
  { E := Two K.E K'.E
    top := inferInstance
    t2 := inferInstance
    conn := inferInstance
    c := pairC K K'
    r := fun p => min (K.r p.1) (K'.r p.2)
    a := pairA K K'
    pos := fun p => lt_min (K.pos _) (K'.pos _)
    centre := fun p => by
      rw [pairC,map_zero,map_zero,K.centre,K'.centre]
    chart := fun p => (K.chart p.1).product (K'.chart p.2)
    cont := fun p => ((K.cont p.1).comp (pr₁ K.E K'.E).continuous.continuousOn
      fun z hz => (pair_mem hz).1).prodMk ((K'.cont p.2).comp
        (pr₂ K.E K'.E).continuous.continuousOn fun z hz => (pair_mem hz).2)
    image := fun p U hU oU => pair_image K K' p U hU oU
    smooth := pairA_smooth K K'
    symm := fun p x hx v w => by
      rw [pairA,two_inner,two_inner,pr₁_diag,pr₂_diag,pr₁_diag,pr₂_diag,
        K.symm _ _ (pair_mem hx).1,K'.symm _ _ (pair_mem hx).2]
    posdef := fun p x hx v hv => by
      rw [pairA,two_inner,pr₁_diag,pr₂_diag,Complex.add_re]
      have nn : ∀ w : K.E, 0 ≤ (Inner.inner ℂ (K.a p.1 (pr₁ K.E K'.E x) w) w).re := fun w => by
        rcases eq_or_ne w 0 with rfl | h
        · rw [inner_zero_right]; exact le_rfl
        · exact (K.posdef _ _ (pair_mem hx).1 w h).le
      have nn' : ∀ w : K'.E, 0 ≤ (Inner.inner ℂ (K'.a p.2 (pr₂ K.E K'.E x) w) w).re := fun w => by
        rcases eq_or_ne w 0 with rfl | h
        · rw [inner_zero_right]; exact le_rfl
        · exact (K'.posdef _ _ (pair_mem hx).2 w h).le
      rcases eq_or_ne (pr₁ K.E K'.E v) 0 with h | h
      · refine add_pos_of_nonneg_of_pos (nn _) (K'.posdef _ _ (pair_mem hx).2 _ fun h' => hv ?_)
        exact two_ext (h.trans (map_zero _).symm) (h'.trans (map_zero _).symm)
      · exact add_pos_of_pos_of_nonneg (K.posdef _ _ (pair_mem hx).1 _ h) (nn' _)
    one := fun p => by
      rw [pairA,map_zero,map_zero,K.one,K'.one,diag_one]
    flat := pairA_flat K K'
    change := pair_change K K' act
    proper := fun C hC => by
      refine ((K.proper _ (hC.image continuous_fst)).prod
        (K'.proper _ (hC.image continuous_snd))).subset ?_
      rintro g ⟨p,hp,hg⟩
      rw [act] at hg
      exact ⟨⟨p.1,⟨p,hp,rfl⟩,⟨_,hg,rfl⟩⟩,⟨p.2,⟨p,hp,rfl⟩,⟨_,hg,rfl⟩⟩⟩
    compact := by
      obtain ⟨C,hC,cC⟩ := K.compact
      obtain ⟨C',hC',cC'⟩ := K'.compact
      refine ⟨C ×ˢ C',hC.prod hC',fun p => ?_⟩
      obtain ⟨g,hg⟩ := cC p.1
      obtain ⟨g',hg'⟩ := cC' p.2
      exact ⟨(g,g'),by rw [act]; exact ⟨hg,hg'⟩⟩ }

/-- The slices of a product are holomorphic. -/
theorem hol_left (y : X') : Hol K (prod K K' act) fun x => (x,y) := fun p =>
  ⟨in₁ K.E K'.E,(in₁ K.E K'.E).contDiff.contDiffAt,map_zero _,Eventually.of_forall fun z => by
    change (K.c p z,y) = pairC K K' (p,y) (in₁ K.E K'.E z)
    rw [pairC,pr₁_in₁,pr₂_in₁,K'.centre]⟩

theorem hol_right (x : X) : Hol K' (prod K K' act) fun y => (x,y) := fun p =>
  ⟨in₂ K.E K'.E,(in₂ K.E K'.E).contDiff.contDiffAt,map_zero _,Eventually.of_forall fun z => by
    change (x,K'.c p z) = pairC K K' (x,p) (in₂ K.E K'.E z)
    rw [pairC,pr₁_in₂,pr₂_in₂,K.centre]⟩
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
