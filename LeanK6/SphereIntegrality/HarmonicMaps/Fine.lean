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

public import LeanK6.SphereIntegrality.HarmonicMaps.Carry
public import LeanK6.SphereIntegrality.HarmonicMaps.Vanish
public import LeanK6.SphereIntegrality.HarmonicMaps.Steady
public import LeanK6.SphereIntegrality.HarmonicMaps.Induct
public import LeanK6.SphereIntegrality.HarmonicMaps.Dilate

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The sheets of an equivariant harmonic map

`EMap` is an equivariant map to the building which is harmonic in the charts.
It has local forms with harmonic volumes at all points of all charts, so its
sheets form a `SheetMap` (`EMap.sheets`). -/
noncomputable section
namespace HarmonicMaps
open Topology Filter Module Metric Set MeasureTheory
open LeanK6.PeriodMaps.Harmonic.Elliptic LeanK6.PeriodMaps.Harmonic.Elliptic.ClosedHermitianForm
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Fine
variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- The proof of `exists_radius` gives arbitrarily small charts. -/
theorem exists_fine (K : ClosedHermitianForm Γ X) (p : X) (J : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ δ, 0 < δ ∧ δ ≤ η ∧ 10*δ ≤ K.r p ∧
    ContDiff ℝ ∞ (K.dev p δ) ∧ Below J univ (K.dev p δ) ε := by
  have four : closedBall (0 : K.E) 4 ⊆ ball 0 10 := closedBall_subset_ball (by norm_num)
  have hf : ContDiffOn ℝ ∞ (fun z => re (K.a p z)-1) (ball 0 (K.r p)) :=
    (K.re_smooth p).sub contDiffOn_const
  obtain ⟨C,C0,hC⟩ := below_scale (K.pos p) hf (by rw [K.one]; exact sub_self _) J
    (by norm_num : (1 : ℝ) ≤ 4)
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_ball four
    ((bump₃ K.E).contDiff.contDiffOn) J
  have M0 := zero_le_one.trans M1
  have r0 := K.pos p
  obtain ⟨P,P0,hP⟩ := below_product (W := K.E) (K.E →L[ℝ] K.E) J
  set D := P*M*C
  have D0 : 0 ≤ D := by positivity
  set δ := min (min 1 (min η (K.r p/10))) (ε/(D+1))
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have δr : δ ≤ K.r p/10 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have δη : δ ≤ η := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have δε : δ ≤ ε/(D+1) := min_le_right _ _
  have δ10 : δ*10 ≤ K.r p := by linarith
  have sm := K.scaled_smooth δ0 δ10 hf
  have off : ∀ {x : K.E}, x ∉ closedBall (0 : K.E) 4 → K.dev p δ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using K.dev_off hy
  refine ⟨δ,δ0,δη,by linarith,contDiff_iff_contDiffAt.mpr fun x => ?_,fun j hj x _ => ?_⟩
  · by_cases hx : x ∈ closedBall (0 : K.E) 4
    · exact (bump₃ K.E).contDiff.contDiffAt.smul (sm.contDiffAt (isOpen_ball.mem_nhds (four hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (off hx)
  · by_cases hx : x ∈ closedBall (0 : K.E) 4
    · have b := hP isOpen_ball four (bump₃ K.E).contDiff.contDiffOn sm hM
        (hC δ δ0 δ1 (by linarith)) j hj x hx
      refine b.trans ?_
      calc P*(M*(C*δ)) = D*δ := by ring
        _ ≤ D*(ε/(D+1)) := by gcongr
        _ = ε*(D/(D+1)) := by ring
        _ ≤ ε*1 := by
            have : D/(D+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            gcongr
        _ = ε := mul_one _
    · rw [((off hx).iteratedFDeriv ℝ j).self_of_nhds]
      have : iteratedFDeriv ℝ j (fun _ : K.E => (0 : K.E →L[ℝ] K.E)) x = 0 := by simp
      rw [this,norm_zero]; exact hε.le

/-- There are arbitrarily small charts in which the equation can be solved. -/
theorem exists_small_scale (K : ClosedHermitianForm Γ X) (p : X) {η : ℝ} (hη : 0 < η) : ∃ δ, 0 < δ ∧ δ ≤ η ∧ 10*δ ≤ K.r p ∧
    Ample (fun x => 1+K.dev p δ x) 1 ∧ Solvable fun x => 1+K.dev p δ x := by
  obtain ⟨J,ε,pε,h⟩ := solvable_of_small K.E
  obtain ⟨δ,δ0,δη,δ10,sm,b⟩ := exists_fine K p (max J 1) (lt_min pε (by norm_num : (0 : ℝ) < 1/4)) hη
  have mild : Mild (fun x => 1+K.dev p δ x) univ 1 := K.dev_mild δ0 δ10 sm (b.mono (le_max_right _ _) subset_rfl (min_le_right _ _))
  refine ⟨δ,δ0,δη,δ10,⟨contDiff_const.add sm,fun k => ?_,mild⟩,
    h (K.dev p δ) 1 sm (fun x hx => K.dev_off hx) (b.mono (le_max_left _ _) subset_rfl (min_le_left _ _)) mild⟩
  obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_univ (subset_univ _)
    (contDiff_const.add sm : ContDiff ℝ ∞ fun x => 1+K.dev p δ x).contDiffOn k
  obtain ⟨M',M1',hM'⟩ := exists_below (isCompact_closedBall (0 : K.E) 4) isOpen_univ (subset_univ _)
    (contDiff_const : ContDiff ℝ ∞ fun _ : K.E => (1 : K.E →L[ℝ] K.E)).contDiffOn k
  have M0 := zero_le_one.trans M1
  have M0' := zero_le_one.trans M1'
  refine ⟨M+M',by positivity,fun j hj x _ => ?_⟩
  by_cases hx : x ∈ closedBall (0 : K.E) 4
  · exact (hM j hj x hx).trans (by linarith)
  · have z : (fun x => 1+K.dev p δ x) =ᶠ[𝓝 x] fun _ => 1 := by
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
end Fine

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K]
  {n : ℕ} {W : Type} [AddCommGroup W] [Module K W]

/-- The real orthonormal basis of the chart space. -/
abbrev stdO (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] := stdOrthonormalBasis ℝ E

/-- An equivariant map to the norms with constant volume, which is harmonic in
small charts and has a uniform Lipschitz constant. -/
structure EMap (A : ClosedHermitianForm Γ X) (n : ℕ) (ρ : Γ →* End K W) [MeasurableSpace A.E] [BorelSpace A.E] where
  u : X → Bld K W n
  equi : ∀ g x v, (u (g • x)).val (ρ g v) = (u x).val v
  b₀ : Basis (Fin n) K W
  unit : ∀ x, lvol b₀ (u x).val = 0
  harm : ∀ p, ∃ (s : ℝ) (σ : A.E → A.E →L[ℝ] A.E) (w : A.E → ℝ) (R : ℝ) (v : A.E → Bld K W n), 0 < s ∧ Geo volume (stdO A.E) σ w R ∧
    HMap volume (stdO A.E) σ w R v ∧ ∀ x ∈ ball (0 : A.E) R, s • x ∈ ball (0 : A.E) (A.r p) ∧ v x = u (A.c p (s • x)) ∧
      Frame (re (A.a p (s • x))) fun k => σ x (stdO A.E k)
  lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ p, ∀ᶠ z in 𝓝 (0 : A.E), dist (u (A.c p z)) (u p) ≤ Λ*‖z‖

/-- The equation in other coordinates. -/
theorem lapl_move (A : ClosedHermitianForm Γ X) {p q : X} {g : Γ} {y : A.E} {φ : A.E → A.E} (hy : y ∈ ball (0 : A.E) (A.r q))
    (hφ : ∀ᶠ z in 𝓝 y, ContDiffAt ℂ ∞ φ z) (hp : φ y ∈ ball (0 : A.E) (A.r p)) (e : ∀ᶠ z in 𝓝 y, A.c q z = g • A.c p (φ z)) {Q : A.E → ℝ}
    (s : ContDiffAt ℝ ∞ Q (φ y)) (h : ∀ᶠ z in 𝓝 (φ y), lapl (fun z => re (A.a p z)) Q z = 0) :
    ∀ᶠ z in 𝓝 y, lapl (fun z => re (A.a q z)) (Q ∘ φ) z = 0 := by
  have cφ : ContinuousAt φ y := hφ.self_of_nhds.continuousAt
  filter_upwards [hφ.eventually_nhds,e.eventually_nhds,isOpen_ball.mem_nhds hy,cφ.eventually (isOpen_ball.mem_nhds hp),cφ.eventually h,
    cφ.eventually ((s.of_le two_inf).eventually two_finite)] with z h₁ h₂ h₃ h₄ h₅ h₆
  have t := trace_change (h₁.self_of_nhds.of_le two_inf) (b := A.a q z) (A.symm q z h₃) (fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [inner_zero_right]; exact le_rfl
    · exact (A.posdef q z h₃ v hv).le) (A.metric_law h₃ h₁.self_of_nhds h₄ h₂) h₆
  exact t.trans h₅

namespace EMap
variable {A : ClosedHermitianForm Γ X} {ρ : Γ →* End K W} [MeasurableSpace A.E] [BorelSpace A.E] (U : EMap A n ρ)

/-- The local form at the centre of a chart. -/
theorem centre_form [Nontrivial A.E] (p : X) : ∃ F : Form (fun z => U.u (A.c p z)) 0, ∀ a, ∀ᶠ z in 𝓝 0, lapl (fun z => re (A.a p z)) (F.S a) z = 0 := by
  obtain ⟨s,σ,w,R,v,s0,geo,h,ev⟩ := U.harm p
  obtain ⟨k,_,_,_,⟨r⟩⟩ := exists_residue K
  have : ProperSpace k := by
    have := Fintype.ofFinite k
    exact ⟨fun x r => (Set.toFinite _).isCompact⟩
  obtain ⟨ι,_,_,V,hV,κ,β,⟨R₁,R₁0,al⟩,near⟩ := claim volume (stdO A.E) n K k r W σ w R v geo h
  have R0 := geo.pos
  obtain ⟨δ,δ0,δη,δ10,am,sol⟩ := exists_small_scale A p (η := s*(min R R₁/4)) (by positivity)
  set t := δ/s with ht
  have t0 : 0 < t := by positivity
  have st : s*t = δ := by rw [ht]; field_simp
  have t4 : t ≤ min R R₁/4 := by rw [ht,div_le_iff₀ s0]; linarith
  have inb : ∀ x ∈ ball (0 : A.E) 3, t • x ∈ ball (0 : A.E) (min R R₁) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul,Real.norm_of_nonneg t0.le]
    have : 0 < min R R₁ := lt_min R0 R₁0
    nlinarith [norm_nonneg x]
  have hv := h.affine volume (stdO A.E) 0 (R' := 3) t0 fun z hz => by
    rw [zero_add]; exact ball_subset_ball (min_le_left _ _) (inb z hz)
  simp only [zero_add] at hv
  obtain ⟨C,hC⟩ := along_sum hV β U.b₀
  have fr : ∀ x ∈ ball (0 : A.E) 3, Frame (1+A.dev p δ x) fun k => σ (t • x) (stdO A.E k) := fun x hx => by
    rw [A.dev_near (ball_subset_ball (by norm_num) hx)]
    have := (ev _ (ball_subset_ball (min_le_left _ _) (inb x hx))).2.2
    rwa [smul_smul,st] at this
  have key := fun a => vol_smooth volume (stdO A.E) hv le_rfl am sol fr β (c := C) (fun x hx => by
    have m := inb x hx
    rw [hC _ (al _ (ball_subset_ball (min_le_right _ _) m)),(ev _ (ball_subset_ball (min_le_left _ _) m)).2.1,U.unit,zero_add]) a
  -- the form for the scaled map
  have z0 : (0 : A.E) ∈ ball (0 : A.E) 1 := mem_ball_self one_pos
  have sc : ∀ c : ℝ, Continuous fun z : A.E => c • z := fun c => continuous_const_smul c
  have sm : ∀ a, ContDiffAt ℝ ∞ (fun x => bvol β (v x).val a) 0 := fun a => by
    have h₁ := ((key a).1.contDiffAt (isOpen_ball.mem_nhds z0))
    have h₂ : ContDiffAt ℝ ∞ (fun x : A.E => t⁻¹ • x) 0 := (contDiff_const_smul _).contDiffAt
    have := ContDiffAt.comp (0 : A.E) (g := fun x => bvol β (v (t • x)).val a) (f := fun x : A.E => t⁻¹ • x) (by beta_reduce; rw [smul_zero]; exact h₁) h₂
    refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
    change _ = bvol β (v (t • t⁻¹ • x)).val a
    rw [smul_inv_smul₀ t0.ne']
  let F₀ : Form v 0 := ⟨ι,V,hV,κ,β,mem_of_superset (ball_mem_nhds 0 R₁0) al,near,sm⟩
  have e₁ : (fun x : A.E => v (s⁻¹ • x)) =ᶠ[𝓝 0] fun z => U.u (A.c p z) := by
    have : ∀ᶠ x : A.E in 𝓝 0, s⁻¹ • x ∈ ball (0 : A.E) R := (sc s⁻¹).continuousAt.eventually (by beta_reduce; rw [smul_zero]; exact ball_mem_nhds 0 R0)
    filter_upwards [this] with x hx
    rw [(ev _ hx).2.1,smul_inv_smul₀ s0.ne']
  let F := (F₀.pull (φ := fun x : A.E => s⁻¹ • x) (z := 0) (contDiff_const_smul _).contDiffAt (smul_zero _)).congr e₁
  refine ⟨F,fun a => ?_⟩
  let G : A.E → ℝ := fun x => bvol β (v (t • x)).val a
  let L : A.E →L[ℝ] A.E := δ⁻¹•ContinuousLinearMap.id ℝ A.E
  have e₂ : F.S a =ᶠ[𝓝 0] G ∘ L := by
    refine (Form.congr_S _ e₁ a).trans (.of_forall fun x => ?_)
    change bvol β (v (s⁻¹ • x)).val a = bvol β (v (t • δ⁻¹ • x)).val a
    have : t*δ⁻¹ = s⁻¹ := by rw [ht]; field_simp
    rw [smul_smul,this]
  have n : ∀ᶠ x : A.E in 𝓝 0, L x ∈ ball (0 : A.E) 1 := L.continuous.continuousAt.eventually (by rw [map_zero]; exact isOpen_ball.mem_nhds z0)
  filter_upwards [e₂.eventually_nhds,n] with x hx mx
  have sG : ContDiffAt ℝ 2 G (L x) := ((key a).1.contDiffAt (isOpen_ball.mem_nhds mx)).of_le two_inf
  have hL : hess L x = 0 := by
    rw [hess,funext fun x => L.fderiv (x := x)]; exact (hasFDerivAt_const _ _).fderiv
  have H : ∀ a b, hess (G ∘ L) x a b = δ⁻¹*(δ⁻¹*hess G (L x) a b) := fun a b => by
    rw [hess_comp sG L.contDiff.contDiffAt,hL,L.fderiv]
    change hess G (L x) (δ⁻¹•a) (δ⁻¹•b)+fderiv ℝ G (L x) 0 = _
    rw [map_smul,map_smul,map_zero,add_zero]; rfl
  have q := (key a).2 _ mx
  rw [lapl,A.dev_near (ball_subset_ball (by norm_num) mx)] at q
  have dx : δ • L x = x := smul_inv_smul₀ δ0.ne' x
  rw [dx] at q
  rw [lapl,hess_congr hx,tr₂]
  simp_rw [H]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  change δ⁻¹*(δ⁻¹*tr₂ (re (A.a p x)) (hess G (L x))) = 0
  rw [q,mul_zero,mul_zero]
end EMap
end HarmonicMaps
