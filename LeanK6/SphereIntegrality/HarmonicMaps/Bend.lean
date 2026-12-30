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

public import LeanK6.SphereIntegrality.HarmonicMaps.Ridge
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The second derivative of the cutoff function -/
noncomputable section
namespace HarmonicMaps.Coincide
open Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

section General
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem two_norm (u : E → F) (x : E) : ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]

/-- A function of degree two. -/
def quad (B : E →L[ℝ] E →L[ℝ] F) (k : F) (x : E) : F := B x x+k
theorem quad_smooth (B : E →L[ℝ] E →L[ℝ] F) (k : F) : ContDiff ℝ ∞ (quad B k) :=
  (B.contDiff.clm_apply contDiff_id).add contDiff_const
theorem quad_first (B : E →L[ℝ] E →L[ℝ] F) (k : F) : fderiv ℝ (quad B k) = fun x => (B+B.flip) x := by
  funext x
  have := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  refine ((this.add_const k).fderiv).trans ?_
  ext h; simp
theorem quad_second (B : E →L[ℝ] E →L[ℝ] F) (k : F) (x : E) : fderiv ℝ (fderiv ℝ (quad B k)) x = B+B.flip := by
  rw [quad_first]; exact (B+B.flip).fderiv
theorem op_add (A B : E →L[ℝ] E →L[ℝ] F) {s : ℝ} (hs : 0 ≤ s) : ‖A+s•B‖ ≤ ‖A‖+s*‖B‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_smul_le s B).trans_eq
    (by rw [Real.norm_of_nonneg hs])))

theorem even_first {F : E → ℝ} (s : ContDiff ℝ ∞ F) (e : ∀ x, F (-x) = F x) {C : ℝ}
    (h : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (x : E) : ‖fderiv ℝ F x‖ ≤ C*‖x‖ := by
  have z : fderiv ℝ F 0 = 0 := by
    have a := (s.differentiable (by simp) (0 : E)).hasFDerivAt
    have b : HasFDerivAt F (fderiv ℝ F 0) (-(0 : E)) := by rwa [neg_zero]
    have c := b.comp (0 : E) (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).neg
    have d : F ∘ Neg.neg = F := funext e
    change HasFDerivAt (F ∘ Neg.neg) _ _ at c
    rw [d] at c
    have k := a.unique c
    ext v
    have := congrArg (fun A : E →L[ℝ] ℝ => A v) k
    simp at this
    change _ = (0 : ℝ)
    linarith
  have s' : ContDiff ℝ ∞ (fderiv ℝ F) := s.fderiv_right (by simp)
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ F)
    (fun y _ => s'.differentiable (by simp) y) (fun y _ => h y) (Set.mem_univ 0) (Set.mem_univ x)
  rwa [z,sub_zero,sub_zero] at this

theorem convex_second {F : E → ℝ} (s : ContDiff ℝ ∞ F) (c : ConvexOn ℝ Set.univ F) (x h : E) :
    0 ≤ fderiv ℝ (fderiv ℝ F) x h h := by
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x+t•h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have d : ∀ t, HasDerivAt (fun t : ℝ => F (x+t•h)) (fderiv ℝ F (x+t•h) h) t := fun t =>
    (s.differentiable (by simp) (x+t•h)).hasFDerivAt.comp_hasDerivAt t (l t)
  have s' : ContDiff ℝ ∞ (fderiv ℝ F) := s.fderiv_right (by simp)
  have d' : HasDerivAt (fun t : ℝ => fderiv ℝ F (x+t•h) h) (fderiv ℝ (fderiv ℝ F) x h h) 0 := by
    have a := (s'.differentiable (by simp) (x+(0 : ℝ)•h)).hasFDerivAt.comp_hasDerivAt 0 (l 0)
    have b := a.clm_apply (hasDerivAt_const (0 : ℝ) h)
    simpa using b
  have cv : ConvexOn ℝ Set.univ fun t : ℝ => F (x+t•h) := by
    refine ⟨convex_univ,fun a _ b _ p q hp hq pq => ?_⟩
    have := c.2 (Set.mem_univ (x+a•h)) (Set.mem_univ (x+b•h)) hp hq pq
    have e : p•(x+a•h)+q•(x+b•h) = x+(p•a+q•b)•h := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,pq,one_smul,smul_smul,smul_smul,← add_smul]; rfl
    rwa [e] at this
  have m : Monotone fun t : ℝ => fderiv ℝ F (x+t•h) h := by
    have := cv.monotoneOn_deriv fun t _ => (d t).differentiableAt
    have e : deriv (fun t : ℝ => F (x+t•h)) = fun t : ℝ => fderiv ℝ F (x+t•h) h := funext fun t => (d t).deriv
    rw [e] at this
    exact monotoneOn_univ.mp this
  rw [← d'.deriv]
  exact m.deriv_nonneg
end General

variable {η : Type} [Fintype η] [DecidableEq η] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The deviation from the average. -/
def dev (f : η → η) : (η → V) →L[ℝ] (η → V) := ContinuousLinearMap.id ℝ _-avgL f
theorem dev_apply (f : η → η) (c : η → V) : dev f c = c-avg f c := rfl

def devs (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Finset (η → η)) :
    (η → V) →L[ℝ] (η → V) →L[ℝ] ((η → η) → ℝ) :=
  ∑ f ∈ G, (-big η)•(ContinuousLinearMap.compL ℝ (η → V) ℝ ((η → η) → ℝ)
    (ContinuousLinearMap.single ℝ (fun _ : η → η => ℝ) f)).comp ((dot η V).bilinearComp (dev f) (dev f))

theorem devs_apply (G : Finset (η → η)) (c h : η → V) (f : η → η) :
    devs V G c h f = if f ∈ G then -big η*dot η V (dev f c) (dev f h) else 0 := by
  rw [devs,_root_.sum_apply,_root_.sum_apply,Finset.sum_apply]
  have : ∀ f' : η → η, (((-big η)•(ContinuousLinearMap.compL ℝ (η → V) ℝ ((η → η) → ℝ)
    (ContinuousLinearMap.single ℝ (fun _ : η → η => ℝ) f')).comp ((dot η V).bilinearComp (dev f') (dev f'))) c h) f
      = if f = f' then -big η*dot η V (dev f c) (dev f h) else 0 := fun f' => by
    change -big η*(Pi.single f' (dot η V (dev f' c) (dev f' h)) : (η → η) → ℝ) f = _
    rw [Pi.single_apply]
    split_ifs with e
    · rw [e]
    · rw [mul_zero]
  rw [sum_congr rfl fun f' _ => this f',sum_ite_eq]

/-- The second derivative of the cutoff function is bounded. -/
theorem ridge_second : ∃ C, 0 ≤ C ∧ ∀ c : η → V, ‖fderiv ℝ (fderiv ℝ ridge) c‖ ≤ C := by
  obtain ⟨C₂,h₂,b₂⟩ := crest_second (ι := η → η)
  set N : ℝ := (Fintype.card η : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have K0 := big_pos (η := η)
  set K := big η with hK
  let q : ℝ := ∑ f : η → η, ‖dev (V := V) f‖
  have q0 : 0 ≤ q := sum_nonneg fun f _ => (dev (V := V) f).opNorm_nonneg
  let D₁ : ℝ := 2*K*(N*((N+3)*q))
  let D₂ : ℝ := ∑ G : Finset (η → η), ‖devs V G+(devs V G).flip‖
  have d₁ : 0 ≤ D₁ := by positivity
  have d₂ : 0 ≤ D₂ := sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _
  let D := 1+D₁+D₂
  refine ⟨‖dot η V+(dot η V).flip‖+K⁻¹*(2*(1+C₂)*D^2),by positivity,fun c₀ => ?_⟩
  obtain ⟨f₀,hf₀⟩ := top_mem (val c₀)
  let G : Finset (η → η) := univ.filter fun f => val c₀ f₀ < val c₀ f+5/2
  have hG : ∀ f, f ∈ G ↔ val c₀ f₀ < val c₀ f+5/2 := fun f => by simp [G]
  let k : (η → η) → ℝ := fun f => if f ∈ G then K*spare f else K*(spare f-sq (dev f c₀))
  let w : (η → V) → (η → η) → ℝ := quad (devs V G) k
  have w₀ : ∀ c f, w c f = if f ∈ G then K*(spare f-sq (dev f c)) else K*(spare f-sq (dev f c₀)) := fun c f => by
    change devs V G c c f+k f = _
    rw [devs_apply]
    simp only [k]
    split_ifs
    · rw [dot_self,← hK]; ring
    · ring
  have vd : ∀ (c : η → V) f, val c f = K*(spare f-sq (dev f c))+K*sq c := fun c f => by
    rw [val,sq_avg,dev_apply]; ring
  -- the cutoff function near the point
  have near : ∀ᶠ c in 𝓝 c₀, ridge c = quad (dot η V) 0 c+K⁻¹*crest (w c) := by
    have wc : ∀ f, Continuous fun c => w c f+K*sq c := fun f => by
      have c₁ : Continuous w := (quad_smooth _ _).continuous
      have c₂ : Continuous fun c => w c f := (continuous_apply f).comp c₁
      exact c₂.add (continuous_const.mul sq_smooth.continuous)
    have e₀ : ∀ f, w c₀ f+K*sq c₀ = val c₀ f := fun f => by rw [w₀,vd]; split_ifs <;> rfl
    have a : ∀ᶠ c in 𝓝 c₀, ∀ f, f ∉ G → val c f+2 < val c f₀ := by
      refine eventually_all.mpr fun f => ?_
      by_cases hf : f ∈ G
      · exact Eventually.of_forall fun c h => (h hf).elim
      · have := not_lt.mp ((hG f).not.mp hf)
        exact (((val_cont' f).add continuous_const).continuousAt.eventually_lt (val_cont' f₀).continuousAt
          (by change val c₀ f+2 < _; linarith)).mono fun c h _ => h
    have b : ∀ᶠ c in 𝓝 c₀, ∀ f, f ∉ G → w c f+K*sq c+2 < w c f₀+K*sq c := by
      refine eventually_all.mpr fun f => ?_
      by_cases hf : f ∈ G
      · exact Eventually.of_forall fun c h => (h hf).elim
      · have := not_lt.mp ((hG f).not.mp hf)
        exact (((wc f).add continuous_const).continuousAt.eventually_lt (wc f₀).continuousAt
          (by change w c₀ f+K*sq c₀+2 < _; rw [e₀,e₀]; linarith)).mono fun c h _ => h
    filter_upwards [a,b] with c h h'
    have : crest (val c) = crest (fun f => w c f+K*sq c) :=
      crest_congr (G : Set (η → η)) (fun f hf => by rw [w₀,ite_eq_left (Finset.mem_coe.mp hf),vd])
        (fun f hf => ⟨f₀,h f fun q => hf (Finset.mem_coe.mpr q)⟩) (fun f hf => ⟨f₀,h' f fun q => hf (Finset.mem_coe.mpr q)⟩)
    rw [ridge,this,crest_shift,quad,dot_self,← hK,mul_add,← mul_assoc,inv_mul_cancel₀ K0.ne']
    ring
  -- the inner function
  have small : ∀ f ∈ G, sq (dev f c₀) ≤ (N+3)^2 := fun f hf => by
    have h := (hG f).mp hf
    have h' := le_top (val c₀) id
    rw [hf₀] at h'
    have i : val c₀ id = K*(spare (id : η → η)+sq c₀) := by
      rw [val,avg_const (f := id) (e := c₀) fun i j e => congrArg c₀ e]; ring
    rw [vd c₀ f] at h
    have s₁ := spare_nonneg (id : η → η)
    have s₂ := spare_le f
    have K3 : 3 ≤ K := by rw [hK,big]; nlinarith [sq_nonneg (Fintype.card η : ℝ)]
    have t : K*sq (dev f c₀) < K*(N+1) := by nlinarith
    have := lt_of_mul_lt_mul_left t K0.le
    nlinarith
  have wone : ‖fderiv ℝ w c₀‖ ≤ D₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ d₁ fun h => ?_
    rw [show fderiv ℝ w = _ from quad_first _ _]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f => ?_
    change ‖devs V G c₀ h f+devs V G h c₀ f‖ ≤ _
    rw [devs_apply,devs_apply]
    split_ifs with hf
    · have sy : dot η V (dev f h) (dev f c₀) = dot η V (dev f c₀) (dev f h) := by
        rw [dot_apply,dot_apply]; exact sum_congr rfl fun i _ => real_inner_comm _ _
      have t : |dot η V (dev f c₀) (dev f h)| ≤ N*((N+3)*(q*‖h‖)) := by
        rw [dot_apply]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (N+3)*(q*‖h‖)) fun i _ => ?_).trans
          (by simp [hN]))
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        · have := (single_le_sum (f := fun i => ‖dev f c₀ i‖^2) (fun _ _ => by positivity) (mem_univ i)).trans (small f hf)
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
        · refine (norm_le_pi_norm _ i).trans (((dev f).le_opNorm h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
          exact single_le_sum (f := fun f : η → η => ‖dev (V := V) f‖) (fun f _ => (dev (V := V) f).opNorm_nonneg) (mem_univ f)
      rw [sy,← two_mul,← mul_assoc,Real.norm_eq_abs,abs_mul]
      have : |2*(-K)| = 2*K := by rw [abs_mul,abs_neg,abs_of_pos K0]; norm_num
      rw [this]
      calc _ ≤ 2*K*(N*((N+3)*(q*‖h‖))) := mul_le_mul_of_nonneg_left t (by positivity)
        _ = _ := by simp only [D₁]; ring
    · simp only [add_zero,norm_zero]; positivity
  have wtwo : ‖fderiv ℝ (fderiv ℝ w) c₀‖ ≤ D₂ := by
    rw [show fderiv ℝ (fderiv ℝ w) c₀ = _ from quad_second _ _ _]
    exact single_le_sum (f := fun G : Finset (η → η) => ‖devs V G+(devs V G).flip‖) (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (mem_univ G)
  have D1 : 1 ≤ D := by simp only [D]; linarith
  let g : ((η → η) → ℝ) → ℝ := fun v => crest v-crest (w c₀)
  have sg : ContDiff ℝ ∞ g := crest_smooth.sub contDiff_const
  have dg : fderiv ℝ g = fderiv ℝ crest := funext fun v => fderiv_sub_const _
  have sw : ContDiff ℝ ∞ w := quad_smooth _ _
  have comp : ‖iteratedFDeriv ℝ 2 (g ∘ w) c₀‖ ≤ 2*(1+C₂)*D^2 := by
    have := norm_iteratedFDeriv_comp_le (N := ∞) (n := 2) sg sw (WithTop.coe_le_coe.mpr (_root_.le_top : (2 : ℕ∞) ≤ ⊤)) c₀ (C := 1+C₂) (D := D) ?_ ?_
    · simpa using this
    · intro i hi
      interval_cases i
      · rw [norm_iteratedFDeriv_zero]; simp only [g,sub_self,norm_zero]; linarith
      · rw [norm_iteratedFDeriv_one,dg]; linarith [crest_first (w c₀)]
      · rw [two_norm,dg]; linarith [b₂ (w c₀)]
    · intro i h1 h2
      interval_cases i
      · rw [norm_iteratedFDeriv_one,pow_one]; refine wone.trans ?_; simp only [D]; linarith
      · rw [two_norm]; refine wtwo.trans ?_
        have : D ≤ D^2 := by nlinarith
        refine le_trans ?_ this; simp only [D]; linarith
  have near' : ridge =ᶠ[𝓝 c₀] (quad (dot η V) 0+K⁻¹•(g ∘ w))+fun _ => K⁻¹*crest (w c₀) := near.mono fun c h => by
    rw [h]; simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,g,smul_eq_mul]; ring
  have s1 : ContDiff ℝ ∞ (quad (dot η V) 0) := quad_smooth _ _
  have s2 : ContDiff ℝ ∞ (g ∘ w) := sg.comp sw
  rw [near'.fderiv.fderiv_eq]
  have e : fderiv ℝ ((quad (dot η V) 0+K⁻¹•(g ∘ w))+fun _ => K⁻¹*crest (w c₀))
      = fderiv ℝ (quad (dot η V) 0)+K⁻¹•fderiv ℝ (g ∘ w) := by
    funext c
    rw [Pi.add_apply,Pi.smul_apply]
    have a := (s1.differentiable (by simp) c).hasFDerivAt
    have b := (s2.differentiable (by simp) c).hasFDerivAt
    exact ((a.add (b.const_smul K⁻¹)).add_const _).fderiv
  have s1' : ContDiff ℝ ∞ (fderiv ℝ (quad (dot η V) 0)) := s1.fderiv_right (by simp)
  have s2' : ContDiff ℝ ∞ (fderiv ℝ (g ∘ w)) := s2.fderiv_right (by simp)
  rw [e,fderiv_add (s1'.differentiable (by simp) c₀) ((s2'.differentiable (by simp) c₀).const_smul K⁻¹),
    fderiv_const_smul (s2'.differentiable (by simp) c₀),quad_second]
  refine (op_add _ _ (inv_nonneg.mpr K0.le)).trans (add_le_add le_rfl ?_)
  rw [← two_norm]
  exact mul_le_mul_of_nonneg_left comp (inv_nonneg.mpr K0.le)

theorem ridge_first : ∃ C, 0 ≤ C ∧ (∀ c : η → V, ‖fderiv ℝ (fderiv ℝ ridge) c‖ ≤ C) ∧
    ∀ c : η → V, ‖fderiv ℝ ridge c‖ ≤ C*‖c‖ := by
  obtain ⟨C,h₀,h⟩ := ridge_second (η := η) (V := V)
  exact ⟨C,h₀,h,even_first ridge_smooth ridge_neg h⟩

theorem ridge_nonneg (c h : η → V) : 0 ≤ fderiv ℝ (fderiv ℝ ridge) c h h :=
  convex_second ridge_smooth ridge_convex c h

theorem spare_same {f g : η → η} (h : ∀ i j, f i = f j ↔ g i = g j) : spare f = spare g := by
  have k : ∀ f g : η → η, (∀ i j, f i = f j → g i = g j) → (univ.image g).card ≤ (univ.image f).card := by
    intro f g h
    refine card_le_card_of_surjOn (fun x => if q : ∃ i, f i = x then g q.choose else x) ?_
    intro y hy
    obtain ⟨i,-,rfl⟩ := mem_image.mp (Finset.mem_coe.mp hy)
    refine ⟨f i,by simp,?_⟩
    have q : ∃ j, f j = f i := ⟨i,rfl⟩
    beta_reduce
    rw [dite_eq_left q]
    exact h _ _ q.choose_spec
  rw [spare,spare,le_antisymm (k g f fun i j => (h i j).mpr) (k f g fun i j => (h i j).mp)]

/-- Far away the cutoff function is the square of the averages over equal entries. -/
theorem ridge_large {c : η → V} {g : η → η} (h : ∀ i j, g i = g j ↔ c i = c j) :
    ∀ᶠ s : ℝ in atTop, ∀ a b : η → V,
      fderiv ℝ (fderiv ℝ ridge) (s•c) a b = 2*dot η V (avg g a) (avg g b) := by
  classical
  let G : Set (η → η) := {f | ∀ i j, f i = f j ↔ g i = g j}
  have K0 := big_pos (η := η)
  have gG : g ∈ G := fun _ _ => Iff.rfl
  -- all other labellings are far from the best one
  have far : ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∀ f, f ∉ G → ∃ f', val (s•c) f+2 < val (s•c) f' := by
    refine (eventually_gt_atTop 0).and (eventually_all.mpr fun f => ?_)
    by_cases hf : f ∈ G
    · exact Eventually.of_forall fun s h => (h hf).elim
    by_cases k : ∀ i j, g i = g j → f i = f j
    · have : ∃ i j, f i = f j ∧ g i ≠ g j := by
        by_contra q; push Not at q; exact hf fun i j => ⟨q i j,k i j⟩
      obtain ⟨i,j,e,n⟩ := this
      have W : 0 < sq (c-avg f c) := by
        refine (sq_nonneg' _).lt_of_ne fun z => n ((h i j).mpr ?_)
        have := sub_eq_zero.mp (sq_zero z.symm)
        rw [this]; exact avg_fib e c
      have t : Tendsto (fun s : ℝ => big η*(s^2*sq (c-avg f c)+(spare g-spare f))) atTop atTop :=
        (tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).atTop_mul_const W)).const_mul_atTop K0
      filter_upwards [t.eventually_gt_atTop 2] with s hs _
      refine ⟨g,?_⟩
      have sc : ∀ x : η → V, sq (s•x) = s^2*sq x := fun x => by
        rw [sq,sq,mul_sum]; exact sum_congr rfl fun i _ => by
          rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      have a : avg g c = c := avg_const fun i j => (h i j).mp
      rw [val,val,map_smul,map_smul,sc,sc,a]
      have e : big η*(s^2*sq c+spare g)-big η*(s^2*sq (avg f c)+spare f)
          = big η*(s^2*sq (c-avg f c)+(spare g-spare f)) := by rw [sq_avg]; ring
      linarith
    · push Not at k
      obtain ⟨i,j,e,n⟩ := k
      refine Eventually.of_forall fun s _ => ?_
      obtain ⟨f',h'⟩ := val_gain (c := s•c) (f := f) (i := i) (j := j)
        (by rw [Pi.smul_apply,Pi.smul_apply,(h i j).mp e]) n
      exact ⟨f',by linarith⟩
  filter_upwards [far] with s ⟨s0,hs⟩ a b
  let z : (η → η) → ℝ := fun f => if f ∈ G then 0 else -3
  have near : ridge =ᶠ[𝓝 (s•c)] quad ((dot η V).bilinearComp (avgL g) (avgL g)) (spare g+(big η)⁻¹*crest z) := by
    have : ∀ᶠ c' in 𝓝 (s•c), ∀ f, f ∉ G → ∃ f', val c' f+2 < val c' f' := by
      refine eventually_all.mpr fun f => ?_
      by_cases hf : f ∈ G
      · exact Eventually.of_forall fun c h => (h hf).elim
      · obtain ⟨f',h'⟩ := hs f hf
        exact (((val_cont' f).add continuous_const).continuousAt.eventually_lt (val_cont' f').continuousAt
          h').mono fun c h _ => ⟨f',h⟩
    refine this.mono fun c' h' => ?_
    have e : crest (val c') = crest fun f => z f+big η*(sq (avg g c')+spare g) := by
      refine crest_congr G (fun f hf => ?_) h' fun f hf => ⟨g,?_⟩
      · simp only [z,hf,ite_true,zero_add]
        rw [val,spare_same hf,avg_same (f := f) (g := g) (fun i j => (hf i j).symm)]
      · simp only [z,hf,gG,ite_true,ite_false]; linarith
    rw [ridge,e,crest_shift,mul_add,← mul_assoc,inv_mul_cancel₀ K0.ne',quad]
    change _ = dot η V (avg g c') (avg g c')+_
    rw [dot_self]; ring
  rw [near.fderiv.fderiv_eq,quad_second]
  change dot η V (avg g a) (avg g b)+dot η V (avg g b) (avg g a) = _
  have : dot η V (avg g b) (avg g a) = dot η V (avg g a) (avg g b) := by
    rw [dot_apply,dot_apply]; exact sum_congr rfl fun i _ => real_inner_comm _ _
  rw [this]; ring

end HarmonicMaps.Coincide
