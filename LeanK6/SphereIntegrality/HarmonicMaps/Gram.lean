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

public import LeanK6.SphereIntegrality.HarmonicMaps.Bend

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The cutoff function as a function of the inner products

`ridge c` depends only on the matrix of the inner products of the list `c`, and
is a smooth function `gr` of this matrix. In this form it can be used with a
metric which varies from point to point. Near the matrix of a list with
coincidences, `gr` and its derivative do not change if the lists are replaced by
their averages (`gr_near`). -/
noncomputable section
namespace HarmonicMaps.Coincide
open Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {η : Type} [Fintype η] [DecidableEq η] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sum of the squares of the averages, as a linear function of the matrix. -/
def part (f : η → η) : (η → η → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun G => ∑ i, ((univ.filter fun j => f j = f i).card : ℝ)⁻¹*∑ j ∈ univ.filter fun j => f j = f i, G i j
    map_add' := fun G G' => by simp only [Pi.add_apply,sum_add_distrib,mul_add]
    map_smul' := fun s G => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]; ring }

theorem part_apply (f : η → η) (G : η → η → ℝ) :
    part f G = ∑ i, ((univ.filter fun j => f j = f i).card : ℝ)⁻¹*∑ j ∈ univ.filter fun j => f j = f i, G i j := rfl

/-- The matrix of the inner products of two lists. -/
def gram (a c : η → V) (i j : η) : ℝ := ⟪a i,c j⟫

theorem part_gram (f : η → η) (a c : η → V) : part f (gram a c) = ∑ i, ⟪avg f a i,avg f c i⟫ := by
  rw [avg_dot f a fun i j h => avg_fib h c,part_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_apply,inner_smul_right,inner_sum]; rfl

theorem part_sq (f : η → η) (c : η → V) : part f (gram c c) = sq (avg f c) := by
  rw [part_gram,sq]; exact sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

/-- The averages over a finer labelling do not change the values. -/
theorem part_avg {f g : η → η} (h : ∀ i j, g i = g j → f i = f j) (a c : η → V) :
    part f (gram (avg g a) (avg g c)) = part f (gram a c) := by
  rw [part_gram,part_gram,avg_comp h,avg_comp h]

/-- The value of a labelling for a matrix. -/
def valg (G : η → η → ℝ) (f : η → η) : ℝ := big η*(part f G+spare f)

/-- The cutoff function of a matrix. -/
def gr (G : η → η → ℝ) : ℝ := (big η)⁻¹*crest (valg G)

theorem valg_gram (c : η → V) : valg (gram c c) = val c := funext fun f => by rw [valg,val,part_sq]
theorem gr_gram (c : η → V) : gr (gram c c) = ridge c := by rw [gr,ridge,valg_gram]

theorem valg_smooth : ContDiff ℝ ∞ (valg : (η → η → ℝ) → (η → η) → ℝ) :=
  contDiff_pi.mpr fun f => contDiff_const.mul ((part f).contDiff.add contDiff_const)
theorem gr_smooth : ContDiff ℝ ∞ (gr : (η → η → ℝ) → ℝ) := contDiff_const.mul (crest_smooth.comp valg_smooth)

/-- The first derivative of the cutoff function is bounded. -/
theorem gr_first : ∃ C, 0 ≤ C ∧ ∀ G : η → η → ℝ, ‖fderiv ℝ gr G‖ ≤ C := by
  have K0 := big_pos (η := η)
  let C : ℝ := ∑ f : η → η, ‖part f‖
  have C0 : 0 ≤ C := sum_nonneg fun f _ => (part f).opNorm_nonneg
  refine ⟨C,C0,fun G => ?_⟩
  have l : LipschitzWith C.toNNReal (gr : (η → η → ℝ) → ℝ) := LipschitzWith.of_dist_le_mul fun G G' => by
    rw [Real.coe_toNNReal C C0,Real.dist_eq,dist_eq_norm,gr,gr,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr K0),inv_mul_le_iff₀ K0]
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (crest : ((η → η) → ℝ) → ℝ))
      (fun y _ => crest_smooth.differentiable (by simp) y) (fun y _ => crest_first y) (Set.mem_univ (valg G')) (Set.mem_univ (valg G))
    rw [one_mul,Real.norm_eq_abs] at h
    refine h.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f => ?_)
    have e : (valg G-valg G') f = big η*part f (G-G') := by rw [Pi.sub_apply,valg,valg,map_sub]; ring
    rw [e,Real.norm_eq_abs,abs_mul,abs_of_pos K0]
    refine mul_le_mul_of_nonneg_left (((part f).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) K0.le
    exact single_le_sum (f := fun f : η → η => ‖part f‖) (fun f _ => (part f).opNorm_nonneg) (mem_univ f)
  exact (norm_fderiv_le_of_lipschitz ℝ l).trans_eq (Real.coe_toNNReal C C0)

/-- Near the matrix of a list with coincidences only the values of the coarser labellings matter. -/
theorem gr_near [FiniteDimensional ℝ V] {c₀ : η → V} {g : η → η} (h : ∀ i j, g i = g j → c₀ i = c₀ j) :
    ∃ U : Set (η → η → ℝ), IsOpen U ∧ gram c₀ c₀ ∈ U ∧ ∀ G ∈ U, ∀ G' ∈ U,
      (∀ f : η → η, (∀ i j, g i = g j → f i = f j) → part f G = part f G') → gr G = gr G' := by
  have far : ∀ᶠ G in 𝓝 (gram c₀ c₀), ∀ f : η → η, ¬(∀ i j, g i = g j → f i = f j) → ∃ f', valg G f+2 < valg G f' := by
    refine eventually_all.mpr fun f => ?_
    by_cases hf : ∀ i j, g i = g j → f i = f j
    · exact Eventually.of_forall fun c h => (h hf).elim
    · push Not at hf
      obtain ⟨i,j,e,n⟩ := hf
      obtain ⟨f',h'⟩ := val_gain (h i j e) n
      have c : ∀ f : η → η, Continuous fun G : η → η → ℝ => valg G f := fun f => (continuous_apply f).comp valg_smooth.continuous
      have : ∀ᶠ G in 𝓝 (gram c₀ c₀), valg G f+2 < valg G f' :=
        ((c f).add continuous_const).continuousAt.eventually_lt (c f').continuousAt (by
          change valg (gram c₀ c₀) f+2 < _; rw [valg_gram]; linarith)
      exact this.mono fun c hc _ => ⟨f',hc⟩
  obtain ⟨U,hU,oU,mU⟩ := eventually_nhds_iff.mp far
  refine ⟨U,oU,mU,fun G hG G' hG' e => ?_⟩
  rw [gr,gr]; congr 1
  exact crest_congr {f | ∀ i j, g i = g j → f i = f j} (fun f hf => by rw [valg,valg,e f hf]) (hU G hG) (hU G' hG')

/-- The derivative in two directions with the same values of the coarser labellings. -/
theorem gr_near_deriv {U : Set (η → η → ℝ)} {g : η → η} (oU : IsOpen U)
    (h : ∀ G ∈ U, ∀ G' ∈ U, (∀ f : η → η, (∀ i j, g i = g j → f i = f j) → part f G = part f G') → gr G = gr G')
    {G G' M M' : η → η → ℝ} (hG : G ∈ U) (hG' : G' ∈ U)
    (e : ∀ f : η → η, (∀ i j, g i = g j → f i = f j) → part f G = part f G')
    (e' : ∀ f : η → η, (∀ i j, g i = g j → f i = f j) → part f M = part f M') : fderiv ℝ gr G M = fderiv ℝ gr G' M' := by
  have d : ∀ G M : η → η → ℝ, HasDerivAt (fun t : ℝ => gr (G+t•M)) (fderiv ℝ gr G M) 0 := fun G M => by
    have l : HasDerivAt (fun t : ℝ => G+t•M) M 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const M).const_add G
    have b : HasFDerivAt gr (fderiv ℝ gr G) (G+(0 : ℝ)•M) := by
      rw [zero_smul,add_zero]; exact (gr_smooth.differentiable (by simp) G).hasFDerivAt
    exact b.comp_hasDerivAt 0 l
  have t : ∀ {G M : η → η → ℝ}, G ∈ U → ∀ᶠ t : ℝ in 𝓝 0, G+t•M ∈ U := fun {G M} hG => by
    have : Continuous fun t : ℝ => G+t•M := by fun_prop
    exact this.continuousAt.eventually (oU.mem_nhds (by simpa using hG))
  refine (d G M).unique ((d G' M').congr_of_eventuallyEq ?_)
  filter_upwards [t (M := M) hG,t (M := M') hG'] with t h₁ h₂
  exact h _ h₁ _ h₂ fun f hf => by rw [map_add,map_add,map_smul,map_smul,e f hf,e' f hf]

/-- The matrix does not depend on the order of the entries. -/
theorem gr_perm (π : η ≃ η) (G : η → η → ℝ) : gr (fun i j => G (π i) (π j)) = gr G := by
  let Θ : (η → η) ≃ (η → η) := Equiv.arrowCongr π (Equiv.refl η)
  have h : valg (fun i j => G (π i) (π j)) = fun f => valg G (Θ f) := by
    funext f
    have e : Θ f = fun i => f (π.symm i) := rfl
    have s : spare (Θ f) = spare f := by
      rw [e,spare,spare]; congr 3
      ext x; simp only [mem_image,mem_univ,true_and]
      exact ⟨fun ⟨a,h⟩ => ⟨_,h⟩,fun ⟨a,h⟩ => ⟨π a,by simpa using h⟩⟩
    rw [valg,valg,s,part_apply,part_apply,← Equiv.sum_comp π (fun i => ((univ.filter fun j => Θ f j = Θ f i).card : ℝ)⁻¹*_)]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    have m : (univ.filter fun j => Θ f j = Θ f (π i)) = (univ.filter fun j => f j = f i).map π.toEmbedding := by
      ext j; simp only [mem_filter,mem_univ,true_and,Finset.mem_map,e,Equiv.symm_apply_apply]
      exact ⟨fun h => ⟨π.symm j,h,by simp⟩,fun ⟨k,h,r⟩ => by rw [← r]; simpa using h⟩
    rw [m,card_map,sum_map]; rfl
  rw [gr,gr,h,crest_perm]
end HarmonicMaps.Coincide
