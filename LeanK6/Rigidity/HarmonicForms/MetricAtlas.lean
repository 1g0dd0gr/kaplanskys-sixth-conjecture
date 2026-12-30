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

public import LeanK6.Rigidity.HarmonicForms.ClosedHermitianForm
public import LeanK6.Rigidity.HarmonicForms.Metric

@[expose] public section

set_option autoImplicit false

/-! §4.1. The finite system of charts of a Kähler manifold with a proper
cocompact action, and the solution of the linear equation. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (K : ClosedHermitianForm Γ X)

/-- A choice of small charts at all points. -/
structure Scale where
  δ : X → ℝ
  pos : ∀ p, 0 < δ p
  ten : ∀ p, 10*δ p ≤ K.r p
  ample : ∀ p, Ample (fun x => 1+K.dev p (δ p) x) 1
  solvable : ∀ p, Solvable fun x => 1+K.dev p (δ p) x

theorem exists_scale : Nonempty K.Scale := by
  obtain ⟨J,ε,pε,h⟩ := solvable_of_small K.E
  choose δ δ0 δ10 sm b using fun p => K.exists_radius p (max J 1)
    (lt_min pε (by norm_num : (0 : ℝ) < 1/4))
  have mild : ∀ p, Mild (fun x => 1+K.dev p (δ p) x) univ 1 := fun p =>
    K.dev_mild (δ0 p) (δ10 p) (sm p) ((b p).mono (le_max_right _ _) subset_rfl (min_le_right _ _))
  refine ⟨⟨δ,δ0,δ10,fun p => ⟨contDiff_const.add (sm p),fun k => ?_,mild p⟩,fun p =>
    h (K.dev p (δ p)) 1 (sm p) (fun x hx => K.dev_off hx)
      ((b p).mono (le_max_left _ _) subset_rfl (min_le_left _ _)) (mild p)⟩⟩
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_univ (subset_univ _)
    (contDiff_const.add (sm p) : ContDiff ℝ ∞ fun x => 1+K.dev p (δ p) x).contDiffOn k
  obtain ⟨M',M1',hM'⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_univ (subset_univ _)
    (contDiff_const : ContDiff ℝ ∞ fun _ : K.E => (1 : K.E →L[ℝ] K.E)).contDiffOn k
  have M0 := zero_le_one.trans M1
  have M0' := zero_le_one.trans M1'
  refine ⟨M+M',by positivity,fun j hj x _ => ?_⟩
  by_cases hx : x ∈ closedBall (0 : K.E) 4
  · exact (hM j hj x hx).trans (by linarith)
  · have z : (fun x => 1+K.dev p (δ p) x) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [K.dev_off hy,add_zero]
    rw [(z.iteratedFDeriv ℝ j).self_of_nhds]
    have h0 := hM' j hj 0 (mem_closedBall_self (by norm_num))
    have : ‖iteratedFDeriv ℝ j (fun _ : K.E => (1 : K.E →L[ℝ] K.E)) x‖ =
        ‖iteratedFDeriv ℝ j (fun _ : K.E => (1 : K.E →L[ℝ] K.E)) 0‖ := by
      rcases Nat.eq_zero_or_pos j with rfl | pj
      · rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne pj.ne',Pi.zero_apply,Pi.zero_apply]
    rw [this]
    linarith

section Topology
theorem nhds_chart (p : X) {x : K.E} (hx : x ∈ ball (0 : K.E) (K.r p)) :
    letI := K.top; map (K.c p) (𝓝 x) = 𝓝 (K.c p x) := by
  let _ := K.top
  refine le_antisymm ((K.cont p).continuousAt (isOpen_ball.mem_nhds hx)) ?_
  intro s hs
  obtain ⟨t,ht,ot,xt⟩ := _root_.mem_nhds_iff.mp (mem_map.mp hs)
  have o := K.image p (t ∩ ball 0 (K.r p)) inter_subset_right (ot.inter isOpen_ball)
  refine mem_of_superset (o.mem_nhds ⟨x,⟨xt,hx⟩,rfl⟩) ?_
  rintro _ ⟨y,⟨hy,-⟩,rfl⟩
  exact ht hy

theorem smul_cont (g : Γ) : letI := K.top; Continuous fun p : X => g • p := by
  let _ := K.top
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h0 : (0 : K.E) ∈ ball 0 (K.r p) := mem_ball_self (K.pos p)
  have h0' : (0 : K.E) ∈ ball 0 (K.r (g • p)) := mem_ball_self (K.pos _)
  obtain ⟨φ,N,oN,N0,-,φ0,sφ,-,eq,-⟩ := K.change (g • p) p g⁻¹ 0 h0' 0 h0 (by
    rw [K.centre,K.centre,inv_smul_smul])
  have n := K.nhds_chart p h0
  rw [K.centre] at n
  change Tendsto _ (𝓝 p) _
  rw [← n,tendsto_map'_iff]
  have c₁ : ContinuousAt φ 0 := sφ.continuousOn.continuousAt (oN.mem_nhds N0)
  have c₂ : ContinuousAt (K.c (g • p)) (φ 0) := by
    rw [φ0]; exact (K.cont _).continuousAt (isOpen_ball.mem_nhds h0')
  have c₃ : ContinuousAt (fun z => K.c (g • p) (φ z)) 0 := c₂.comp c₁
  change Tendsto _ _ (𝓝 (K.c (g • p) (φ 0))) at c₃
  rw [φ0,K.centre] at c₃
  refine c₃.congr' ?_
  filter_upwards [oN.mem_nhds N0] with z hz
  rw [Function.comp_apply,eq z hz,smul_inv_smul]

variable {K} (s : K.Scale)

theorem Scale.mem {p : X} {R : ℝ} (hR : R ≤ 10) {x : K.E} (hx : x ∈ ball (0 : K.E) R) :
    s.δ p • x ∈ ball (0 : K.E) (K.r p) :=
  K.scaled_mem (s.pos p) (by have := s.ten p; have := s.pos p; nlinarith) hx

theorem Scale.compact (p : X) {R : ℝ} (hR : R < 10) :
    letI := K.top; IsCompact ((fun x => K.c p (s.δ p • x)) '' closedBall 0 R) := by
  let _ := K.top
  refine (isCompact_closedBall (0 : K.E) R).image_of_continuousOn ?_
  exact (K.cont p).comp (continuous_const_smul _).continuousOn fun x hx =>
    s.mem le_rfl (closedBall_subset_ball hR hx)

/-- Finitely many small charts cover the manifold up to the action. -/
theorem Scale.exists_cover : ∃ S : Finset X, ∀ p, ∃ (g : Γ) (q : S), ∃ x ∈ ball (0 : K.E) 1,
    g • K.c q (s.δ q • x) = p := by
  let _ := K.top
  obtain ⟨C,cC,hC⟩ := K.compact
  have o : ∀ q, IsOpen (K.c q '' ball 0 (s.δ q)) := fun q =>
    K.image q _ (ball_subset_ball (by have := s.ten q; have := s.pos q; linarith)) isOpen_ball
  obtain ⟨S,-,hS⟩ := cC.elim_nhds_subcover (fun q => K.c q '' ball 0 (s.δ q))
    fun q _ => (o q).mem_nhds ⟨0,mem_ball_self (s.pos q),K.centre q⟩
  refine ⟨S,fun p => ?_⟩
  obtain ⟨g,hg⟩ := hC p
  obtain ⟨q,hq,x,hx,e⟩ := mem_iUnion₂.mp (hS hg)
  refine ⟨g⁻¹,⟨q,hq⟩,(s.δ q)⁻¹ • x,?_,?_⟩
  · rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (s.pos q)),inv_mul_lt_one₀ (s.pos q)]
    exact hx
  · change g⁻¹ • K.c q (s.δ q • (s.δ q)⁻¹ • x) = p
    rw [smul_inv_smul₀ (s.pos q).ne',e,inv_smul_smul]

theorem tr₂_smul {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] (r : ℝ) (q : W →L[ℝ] W)
    (B : W →L[ℝ] W →L[ℝ] V) : tr₂ (r • q) B = r • tr₂ q B := by
  rw [tr₂,tr₂,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change B (r • q _) _ = _
  rw [map_smul]; rfl

theorem Scale.scaled_change (p q : X) (g : Γ) {x y : K.E} (hx : x ∈ ball (0 : K.E) 4)
    (hy : y ∈ ball (0 : K.E) 4) (h : K.c q (s.δ q • y) = g • K.c p (s.δ p • x)) :
    ∃ (φ : K.E → K.E) (N : Set K.E), IsOpen N ∧ y ∈ N ∧ N ⊆ ball 0 4 ∧ φ y = x ∧
      ContDiffOn ℂ ∞ φ N ∧ MapsTo φ N (ball 0 4) ∧
      (∀ z ∈ N, K.c q (s.δ q • z) = g • K.c p (s.δ p • φ z)) ∧
      ∀ z ∈ N, (s.δ q ^ 2/s.δ p ^ 2) • re (K.a p (s.δ p • φ z)) = re ((fderiv ℂ φ z).comp
        ((K.a q (s.δ q • z)).comp (ContinuousLinearMap.adjoint (fderiv ℂ φ z)))) := by
  have hp := s.pos p
  have hq := s.pos q
  obtain ⟨φ,M,oM,yM,-,φy,sφ,-,eq,law⟩ := K.change p q g _ (s.mem (by norm_num) hx) _
    (s.mem (by norm_num) hy) h
  let m : K.E → K.E := fun z => s.δ q • z
  have cm : Continuous m := continuous_const_smul _
  let ψ : K.E → K.E := fun z => (s.δ p)⁻¹ • φ (s.δ q • z)
  have o₁ : IsOpen (M ∩ φ ⁻¹' ball 0 (s.δ p*4)) :=
    sφ.continuousOn.isOpen_inter_preimage oM isOpen_ball
  have dm : ∀ z, HasFDerivAt (𝕜 := ℂ) m ((s.δ q : ℂ) • ContinuousLinearMap.id ℂ K.E) z := fun z => by
    have := ((hasFDerivAt_id (𝕜 := ℂ) z).const_smul (s.δ q : ℂ))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (Complex.coe_smul (s.δ q) w).symm
  have sm : ContDiff ℂ ∞ m := by
    have : m = fun z => (s.δ q : ℂ) • z := funext fun w => (Complex.coe_smul (s.δ q) w).symm
    rw [this]; exact contDiff_const.smul contDiff_id
  have scale : ∀ z, ψ z = ((s.δ p : ℂ)⁻¹) • φ (m z) := fun z => by
    change (s.δ p)⁻¹ • φ (m z) = _
    rw [← Complex.ofReal_inv]; exact (Complex.coe_smul _ _).symm
  have back : ∀ z, s.δ p • ψ z = φ (m z) := fun z => smul_inv_smul₀ hp.ne' _
  refine ⟨ψ,m ⁻¹' (M ∩ φ ⁻¹' ball 0 (s.δ p*4)) ∩ ball 0 4,(o₁.preimage cm).inter isOpen_ball,
    ⟨⟨yM,?_⟩,hy⟩,inter_subset_right,?_,?_,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · change φ (s.δ q • y) ∈ ball 0 (s.δ p*4)
    rw [φy]
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_lt_mul_of_pos_left hx hp
  · change (s.δ p)⁻¹ • φ (s.δ q • y) = x
    rw [φy,inv_smul_smul₀ hp.ne']
  · rw [funext scale]
    exact contDiffOn_const.smul (sφ.comp sm.contDiffOn fun z hz => hz.1.1)
  · have := hz.1.2
    change φ (m z) ∈ ball 0 (s.δ p*4) at this
    rw [mem_ball_zero_iff] at this ⊢
    rw [← back,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at this
    exact lt_of_mul_lt_mul_left this hp.le
  · rw [back]; exact eq _ hz.1.1
  · have hz' : m z ∈ M := hz.1.1
    have d : fderiv ℂ ψ z = ((s.δ p : ℂ)⁻¹*(s.δ q : ℂ)) • fderiv ℂ φ (m z) := by
      have d₁ : HasFDerivAt (𝕜 := ℂ) φ (fderiv ℂ φ (m z)) (m z) :=
        ((sφ.contDiffAt (oM.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
      have d₂ := (d₁.comp z (dm z)).const_smul ((s.δ p : ℂ)⁻¹)
      have e : ψ = fun z => ((s.δ p : ℂ)⁻¹) • (φ ∘ m) z := funext scale
      rw [e]
      refine d₂.fderiv.trans ?_
      rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,smul_smul]
    rw [back,d,law _ hz']
    ext v
    have t : ((starRingEnd ℂ) ((s.δ p : ℂ)⁻¹*(s.δ q : ℂ))) = (s.δ p : ℂ)⁻¹*(s.δ q : ℂ) := by
      rw [map_mul,map_inv₀,Complex.conj_ofReal,Complex.conj_ofReal]
    change (s.δ q ^ 2/s.δ p ^ 2) • (fderiv ℂ φ (m z)) (K.a q (m z)
        (ContinuousLinearMap.adjoint (fderiv ℂ φ (m z)) v)) =
      (((s.δ p : ℂ)⁻¹*(s.δ q : ℂ)) • fderiv ℂ φ (m z)) (K.a q (m z)
        (ContinuousLinearMap.adjoint (((s.δ p : ℂ)⁻¹*(s.δ q : ℂ)) • fderiv ℂ φ (m z)) v))
    rw [map_smulₛₗ,t]
    change _ = ((s.δ p : ℂ)⁻¹*(s.δ q : ℂ)) • fderiv ℂ φ (m z) (K.a q (m z)
      (((s.δ p : ℂ)⁻¹*(s.δ q : ℂ)) • ContinuousLinearMap.adjoint (fderiv ℂ φ (m z)) v))
    rw [map_smul,map_smul,smul_smul,← Complex.coe_smul]
    congr 1
    push_cast
    have : (s.δ p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp

def Scale.rotations (p : X) : Rotations ℝ (fun x : K.E => K.c p (s.δ p • x)) 4 :=
  let R := (K.chart p).real
  { G := R.G
    turn := R.turn
    unit := R.unit
    mul := R.mul
    faithful := R.faithful
    fixed g x hx := by
      rw [← (R.turn g).map_smul]
      exact R.fixed g _ (s.mem (by norm_num) hx)
    orbit x hx y hy e := by
      obtain ⟨g,h⟩ := R.orbit _ (s.mem (by norm_num) hx) _ (s.mem (by norm_num) hy) e
      rw [(R.turn g).map_smul] at h
      exact ⟨g,smul_right_injective _ (s.pos p).ne' h⟩ }

/-- The finite system of charts. -/
def Scale.net : Net Γ X K.E where
  ι := {q // q ∈ s.exists_cover.choose}
  c i x := K.c i (s.δ i • x)
  a i x := re (K.a i (s.δ i • x))
  κ i := (s.δ i ^ 2)⁻¹
  Λ := 1
  pos i := inv_pos.mpr (pow_pos (s.pos i) 2)
  smooth i := K.scaled_smooth (s.pos i) (by have := s.ten i; have := s.pos i; linarith)
    (K.re_smooth i)
  mild i := by
    have h := (s.ample i).mild
    have e : ∀ x ∈ closedBall (0 : K.E) 3, re (K.a i (s.δ i • x)) = 1+K.dev i (s.δ i) x :=
      fun x hx => (K.dev_near (closedBall_subset_ball (by norm_num) hx)).symm
    refine ⟨fun x hx v w => ?_,fun x hx v => ?_,fun x hx v => ?_,fun x hx y hy v => ?_,h.nonneg⟩
    · rw [e x hx]; exact h.symm x (mem_univ x) v w
    · rw [e x hx]; exact h.low x (mem_univ x) v
    · rw [e x hx]; exact h.up x (mem_univ x) v
    · rw [e x hx,e y hy]; exact h.lip x (mem_univ x) y (mem_univ y) v
  cover := s.exists_cover.choose_spec
  chart i := s.rotations i
  finite i j := by
    let _ := K.top
    refine (K.proper _ ((s.compact i (R := 4) (by norm_num)).union
      (s.compact j (R := 4) (by norm_num)))).subset ?_
    rintro g ⟨x,hx,y,hy,h⟩
    exact ⟨_,Or.inl ⟨x,ball_subset_closedBall hx,rfl⟩,Or.inr ⟨y,ball_subset_closedBall hy,h⟩⟩
  closed i j g y hy h := by
    let _ := K.top
    have := K.t2
    have cl := ((s.compact i (R := 3) (by norm_num)).isClosed.preimage (K.smul_cont g⁻¹))
    have c : ContinuousAt (fun y => K.c j (s.δ j • y)) y :=
      ((K.cont j).comp (continuous_const_smul _).continuousOn fun x hx =>
        s.mem (R := 4) (by norm_num) hx).continuousAt (isOpen_ball.mem_nhds hy)
    have n := c.eventually (cl.isOpen_compl.mem_nhds (by
      rintro ⟨x,hx,e⟩
      refine h x hx ?_
      change K.c i (s.δ i • x) = g⁻¹ • K.c j (s.δ j • y) at e
      rw [e,smul_inv_smul]))
    filter_upwards [n] with z hz x hx e
    refine hz ⟨x,hx,?_⟩
    change K.c i (s.δ i • x) = g⁻¹ • K.c j (s.δ j • z)
    rw [e,inv_smul_smul]
  change i j g x hx y hy h := by
    obtain ⟨φ,N,oN,yN,sN,φy,sφ,mφ,eq,law⟩ := s.scaled_change i j g hx hy h
    refine ⟨φ,N,oN,yN,sN,φy,sφ.restrict_scalars ℝ,mφ,eq,fun z hz V _ _ v hv => ?_⟩
    have m := s.mem (p := (j : X)) (R := 4) (by norm_num) (sN hz)
    have t := trace_change ((sφ.contDiffAt (oN.mem_nhds hz)).of_le (by norm_num))
      (b := K.a j (s.δ j • z)) (K.symm j _ m) (fun v => by
        rcases eq_or_ne v 0 with rfl | hv
        · rw [inner_zero_right]; exact le_rfl
        · exact (K.posdef j _ m v hv).le) rfl hv
    rw [← law z hz,tr₂_smul] at t
    rw [lapl,lapl,t,smul_smul]
    congr 1
    have := s.pos i
    have := s.pos j
    field_simp

theorem Scale.solver : s.net.Solver := fun i =>
  ⟨_,1,s.ample i.1,fun _ hx => K.dev_near hx,s.solvable i.1⟩
end Topology

end LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
end
