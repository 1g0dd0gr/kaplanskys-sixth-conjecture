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

public import LeanK6.Rigidity.HarmonicForms.Density
public import LeanK6.Rigidity.HarmonicForms.Partition
public import LeanK6.Rigidity.HarmonicForms.SectorIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

set_option autoImplicit false

/-! §4.1. The integral over a compact quotient of the divergence of an
invariant one-form vanishes. The integral is computed in finitely many
charts with the partition of unity. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic.Net
open Topology Filter Module Metric Set MeasureTheory
open scoped ContDiff

variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A density, a vector density and its divergence, compatible with the
changes of charts. -/
structure Current (N : Net Γ X W) where
  D : N.ι → W → ℝ
  Z : N.ι → W → W
  f : X → ℝ
  pos : ∀ i, ∀ x ∈ ball (0 : W) 4, 0 < D i x
  sD : ∀ i, ContDiffOn ℝ ∞ (D i) (ball 0 4)
  sZ : ∀ i, ContDiffOn ℝ ∞ (Z i) (ball 0 4)
  inv : ∀ (g : Γ) p, f (g • p) = f p
  div : ∀ i, ∀ x ∈ ball (0 : W) 4, trL W (fderiv ℝ (Z i) x) = D i x*f (N.c i x)
  law : ∀ i j (g : Γ), ∀ x ∈ ball (0 : W) 4, ∀ y ∈ ball (0 : W) 4, N.c j y = g • N.c i x →
    ∃ (φ : W → W) (U : Set W), IsOpen U ∧ y ∈ U ∧ U ⊆ ball 0 4 ∧ φ y = x ∧
      ContDiffOn ℝ ∞ φ U ∧ MapsTo φ U (ball 0 4) ∧ (∀ z ∈ U, N.c j z = g • N.c i (φ z)) ∧
      ∀ z ∈ U, D j z = |(fderiv ℝ φ z).det| * D i (φ z) ∧
        fderiv ℝ φ z (Z j z) = |(fderiv ℝ φ z).det| • Z i (φ z)

theorem bump_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : W → V}
    (h : ContDiffOn ℝ ∞ F (ball 0 4)) (h0 : ∀ x, x ∉ closedBall (0 : W) 3 → F x = 0) : Bump F := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,h0⟩
  by_cases hx : x ∈ closedBall (0 : W) 3
  · exact h.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx))
  · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using h0 y hy

theorem Bump.times {k F : W → ℝ} (hk : Bump k) (hF : ContDiffOn ℝ ∞ F (ball 0 4)) :
    Bump fun x => k x*F x :=
  bump_of (hk.1.contDiffOn.mul hF) fun x hx => by rw [hk.2 x hx,zero_mul]

theorem Bump.compact {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : W → V}
    (hh : Bump h) : HasCompactSupport h :=
  HasCompactSupport.intro (isCompact_closedBall (0 : W) 3) hh.2

variable [MeasurableSpace W] [BorelSpace W]

theorem Bump.integrable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : W → V}
    (hh : Bump h) : Integrable h := hh.1.continuous.integrable_of_hasCompactSupport hh.compact

/-- The divergence theorem for a compactly supported vector field. -/
theorem Bump.divergence {Z : W → W} (hZ : Bump Z) : ∫ x, trL W (fderiv ℝ Z x) = 0 := by
  let b := stdOrthonormalBasis ℝ W
  let u : Fin (finrank ℝ W) → W → ℝ := fun k x => inner ℝ (b k) (Z x)
  have bu : ∀ k, Bump (u k) := fun k => ⟨(innerSL ℝ (b k)).contDiff.comp hZ.1,fun x hx => by
    change inner ℝ (b k) (Z x) = 0
    rw [hZ.2 x hx,inner_zero_right]⟩
  have du : ∀ k x, fderiv ℝ (u k) x (b k) = inner ℝ (b k) (fderiv ℝ Z x (b k)) := fun k x =>
    congrArg (fun T : W →L[ℝ] ℝ => T (b k)) (((innerSL ℝ (b k)).hasFDerivAt.comp x
      (hZ.1.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv)
  have cd : ∀ k, Integrable fun x => fderiv ℝ (u k) x (b k) := fun k => by
    refine Continuous.integrable_of_hasCompactSupport
      (((bu k).1.continuous_fderiv (by simp)).clm_apply continuous_const) ?_
    exact ((bu k).compact.fderiv (𝕜 := ℝ)).comp_left (g := fun T : W →L[ℝ] ℝ => T (b k)) rfl
  have each : ∀ k, ∫ x, fderiv ℝ (u k) x (b k) = 0 := by
    intro k
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure W))
      (f := fun _ => (1 : ℝ)) (g := u k) (v := b k) (by simp) (by simpa using cd k)
      (by simpa using (bu k).integrable) (fun x _ => differentiableAt_const _)
      (fun x _ => (bu k).1.contDiffAt.differentiableAt (by simp))
    simpa using h
  simp_rw [trL_apply]
  rw [integral_finsetSum _ fun k _ => (cd k).congr (Eventually.of_forall fun x => du k x)]
  exact Finset.sum_eq_zero fun k _ => (integral_congr_ae
    (Eventually.of_forall fun x => (du k x).symm)).trans (each k)

variable {N : Net Γ X W} (C : N.Current)

omit [MeasurableSpace W] [BorelSpace W] in
theorem Current.compatible (i j : N.ι) (g : Γ) :
    Rotations.Compatible (N.c j) (N.c i) g (C.D j) (C.D i) := by
  intro y hy x hx e
  obtain ⟨φ,U,oU,yU,_,p,d,m,k,l⟩ := C.law i j g x hx y hy e
  exact ⟨φ,U,oU,yU,p,d.differentiableOn (by simp),m,k,by rw [← p]; exact (l y yU).1⟩

theorem Current.weight (i : N.ι) {h : W → ℝ} (hh : Bump h) : Rotations.Weight (C.D i) h :=
  ⟨hh.1.continuous,(C.sD i).continuousOn,hh.compact,
   fun _ e => hh.2 _ fun k => e (closedBall_subset_ball (by norm_num) k),
   (hh.times (C.sD i)).integrable⟩

/-- The change of variables for one element of the group. -/
theorem Current.unfold_one (i j : N.ι) (g : Γ) {h k : W → ℝ} (hh : Bump h) (hk : Bump k) :
    ∫ y, k y*N.ext i h (g⁻¹ • N.c j y)*C.D j y = ∫ x, h x*N.ext j k (g • N.c i x)*C.D i x :=
  (N.chart j).swap (N.chart i) g (C.compatible i j g) (C.compatible j i g⁻¹)
    (C.weight j hk) (C.weight i hh)

/-- Averaging over the group is symmetric for the invariant integral. -/
theorem Current.unfold (i j : N.ι) {h k : W → ℝ} (hh : Bump h) (hk : Bump k) :
    ∫ y, k y*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i h (N.c j y)*C.D j y =
      ∫ x, h x*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j k (N.c i x)*C.D i x := by
  have sub : ∀ x, x ∉ ball (0 : W) 4 → x ∉ closedBall (0 : W) 3 := fun x hx h3 =>
    hx (closedBall_subset_ball (by norm_num) h3)
  have l : ∀ y, k y*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i h (N.c j y)*C.D j y =
      ∑ g ∈ (N.finite i j).toFinset, k y*N.ext i h (g⁻¹ • N.c j y)*C.D j y := by
    intro y
    by_cases hy : y ∈ ball (0 : W) 4
    · rw [av_chart i j h hy,Finset.mul_sum,Finset.sum_mul]; rfl
    · rw [hk.2 y (sub y hy)]; simp
  have r : ∀ x, h x*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j k (N.c i x)*C.D i x =
      ∑ g ∈ (N.finite i j).toFinset, h x*N.ext j k (g • N.c i x)*C.D i x := by
    intro x
    by_cases hx : x ∈ ball (0 : W) 4
    · rw [av_chart j i k hx,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_equiv (Equiv.inv Γ) (fun g => ?_) fun g _ => rfl
      rw [Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨x,hx,y,hy,e⟩
        exact ⟨y,hy,x,hx,by rw [e]; exact (inv_smul_smul g _).symm⟩
      · rintro ⟨x,hx,y,hy,e⟩
        exact ⟨y,hy,x,hx,by rw [e]; exact (smul_inv_smul g _).symm⟩
    · rw [hh.2 x (sub x hx)]; simp
  have il : ∀ g : Γ, Integrable fun y => k y*N.ext i h (g⁻¹ • N.c j y)*C.D j y := fun g =>
    ((hk.times (piece_smooth hh)).times (C.sD j)).integrable
  have ir : ∀ g : Γ, Integrable fun x => h x*N.ext j k (g • N.c i x)*C.D i x := fun g => by
    have := ((hh.times (piece_smooth (g := g⁻¹) (i := j) (j := i) hk)).times (C.sD i)).integrable
    simpa only [inv_inv] using this
  rw [integral_congr_ae (Eventually.of_forall l),integral_congr_ae (Eventually.of_forall r),
    integral_finsetSum _ fun g _ => il g,integral_finsetSum _ fun g _ => ir g]
  exact Finset.sum_congr rfl fun g _ => C.unfold_one i j g hh hk

omit [MeasurableSpace W] [BorelSpace W] in
theorem Current.change_flow (i j : N.ι) (g : Γ) {h : W → ℝ} (hh : ContDiff ℝ ∞ h)
    {x y : W} (hx : x ∈ ball (0 : W) 4) (hy : y ∈ ball (0 : W) 4)
    (e : N.c j y = g • N.c i x) {f : W → ℝ}
    (l : ∀ (φ : W → W), φ y = x → ContinuousAt φ y →
      (∀ᶠ z in 𝓝 y, N.c j z = g • N.c i (φ z)) → f =ᶠ[𝓝 y] h ∘ φ) :
    (C.D j y)⁻¹*fderiv ℝ f y (C.Z j y) = (C.D i x)⁻¹*fderiv ℝ h x (C.Z i x) := by
  obtain ⟨φ,U,oU,yU,_,φy,sφ,_,eq,law⟩ := C.law i j g x hx y hy e
  have dφ := ((sφ.contDiffAt (oU.mem_nhds yU)).differentiableAt (by simp)).hasFDerivAt
  have dh := (hh.contDiffAt (x:=φ y)).differentiableAt (by simp) |>.hasFDerivAt
  obtain ⟨l₁,l₂⟩ := law y yU
  have eφ := l φ φy dφ.continuousAt (mem_of_superset (oU.mem_nhds yU) fun _ hz => eq _ hz)
  rw [eφ.fderiv_eq,(dh.comp y dφ).fderiv]
  change (C.D j y)⁻¹*fderiv ℝ h (φ y) (fderiv ℝ φ y (C.Z j y)) = _
  have p₁ := C.pos j y hy
  have p₂ := C.pos i x hx
  rw [φy] at l₁ l₂
  rw [l₂,l₁,map_smul,smul_eq_mul,φy]
  have d0 : |(fderiv ℝ φ y).det| ≠ 0 := fun z => by
    rw [l₁,z,zero_mul] at p₁; exact lt_irrefl _ p₁
  field_simp

section
omit [MeasurableSpace W] [BorelSpace W]

theorem Current.flow_cont (i : N.ι) {h : W → ℝ} (hh : ContDiff ℝ ∞ h)
    {x : W} (hx : x ∈ ball (0 : W) 4) :
    ContinuousAt (fun y => (C.D i y)⁻¹*fderiv ℝ h y (C.Z i y)) x := by
  have m := isOpen_ball.mem_nhds hx
  exact (((C.sD i).continuousOn.continuousAt m).inv₀ (C.pos i x hx).ne').mul
    ((hh.continuous_fderiv (by norm_num)).continuousAt.clm_apply
      ((C.sZ i).continuousOn.continuousAt m))

theorem Current.turn_flow (i : N.ι) (a : (N.chart i).G) {h : W → ℝ} (hh : ContDiff ℝ ∞ h)
    {x : W} (hx : x ∈ ball (0 : W) 4) :
    (C.D i x)⁻¹*fderiv ℝ (h ∘ (N.chart i).turn a) x (C.Z i x) =
      (C.D i ((N.chart i).turn a x))⁻¹*
      fderiv ℝ h ((N.chart i).turn a x) (C.Z i ((N.chart i).turn a x)) := by
  let α := (N.chart i).turn a
  have m := (C.flow_cont i hh (((N.chart i).mem a).mpr hx)).comp α.continuous.continuousAt
  refine close_eq (C.flow_cont i (hh.comp α.contDiff) hx) m ?_
  apply (((N.chart i).regular_turn a hx).and_eventually (isOpen_ball.mem_nhds hx)).mono
  rintro y ⟨k,hy⟩
  refine C.change_flow i i 1 hh (((N.chart i).mem a).mpr hy) hy
    (by rw [one_smul,(N.chart i).fixed a _ hy]) (fun φ p hφ t => ?_)
  refine (k.germ α.continuous.continuousAt hφ p ?_).fun_comp h
  filter_upwards [t,isOpen_ball.mem_nhds hy] with z u v
  rw [(N.chart i).fixed a _ v]
  simpa only [one_smul] using u

theorem Current.total_flow (i : N.ι) {h : W → ℝ} (hh : ContDiff ℝ ∞ h)
    {x : W} (hx : x ∈ ball (0 : W) 4) :
    (C.D i x)⁻¹*fderiv ℝ ((N.chart i).total h) x (C.Z i x) =
      (N.chart i).total (fun z => (C.D i z)⁻¹*fderiv ℝ h z (C.Z i z)) x := by
  have d (a : (N.chart i).G) : DifferentiableAt ℝ (fun z => h ((N.chart i).turn a z)) x :=
    (hh.comp ((N.chart i).turn a).contDiff).contDiffAt.differentiableAt (by simp)
  unfold Rotations.total
  rw [fderiv_fun_sum fun a _ => d a,sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => C.turn_flow i a hh hx

/-- The derivative of a translate of a function supported in a chart
along the vector field. -/
theorem Current.flow (i j : N.ι) (g : Γ) {h : W → ℝ} (hh : Bump h) {y : W}
    (hy : y ∈ ball (0 : W) 4) :
    (C.D j y)⁻¹*fderiv ℝ (fun z => N.ext i h (g⁻¹ • N.c j z)) y (C.Z j y) =
      N.ext i (fun x => (C.D i x)⁻¹*fderiv ℝ h x (C.Z i x)) (g⁻¹ • N.c j y) := by
  by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c j y = g • N.c i x
  · obtain ⟨x,hx,e⟩ := ex
    rw [ext_translate hx e,← C.total_flow i hh.1 hx]
    refine C.change_flow i j g ((N.chart i).total_smooth hh.1) hx hy e (fun φ p d u => ?_)
    filter_upwards [u,d.eventually (isOpen_ball.mem_nhds (p.symm ▸ hx : φ y ∈ ball (0:W) 4))]
      with z k m using ext_translate m k
  · have z := (piece (g:=g) (i:=i) (j:=j) hh hy).resolve_left
      (fun ⟨x,hx,e⟩ => ex ⟨x,closedBall_subset_ball (by norm_num) hx,e⟩)
    have n : ∀ x ∈ ball (0 : W) 4, N.c i x ≠ g⁻¹ • N.c j y :=
      fun x hx h => ex ⟨x,hx,by rw [h,smul_inv_smul]⟩
    rw [ext_none _ _ n,z.fderiv_eq]
    simp

end

omit [MeasurableSpace W] [BorelSpace W] in
/-- The derivatives of the partition of unity sum to zero. -/
theorem Current.sum_flow (hχ : ∀ i, Bump (N.χ i)) (j : N.ι) {y : W} (hy : y ∈ ball (0 : W) 4) :
    ∑ i, N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (fun x => (C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x))
      (N.c j y) = 0 := by
  have one : (fun _ : X => (1 : ℝ)) ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) :=
    ⟨fun i => contDiffOn_const,fun g p => rfl⟩
  have part : ∀ i, N.part i (fun _ : X => (1 : ℝ)) = N.χ i := fun i => funext fun x => by
    rw [Net.part,smul_eq_mul,mul_one]
  have s : ∀ z ∈ ball (0 : W) 4, ∑ i, ∑ g ∈ (N.finite i j).toFinset,
      N.ext i (N.χ i) (g⁻¹ • N.c j z) = 1 := by
    intro z hz
    have h := sum_part one (N.c j z)
    simp_rw [part] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ =>
      (av_chart (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i j (N.χ i) hz).symm
  have d : ∀ i (g : Γ), DifferentiableAt ℝ (fun z => N.ext i (N.χ i) (g⁻¹ • N.c j z)) y :=
    fun i g => ((piece_smooth (hχ i)).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have e : (fun z => ∑ i, ∑ g ∈ (N.finite i j).toFinset, N.ext i (N.χ i) (g⁻¹ • N.c j z))
      =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using s z hz
  have z := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum fun i _ => DifferentiableAt.fun_sum fun g _ => d i g] at z
  have z' := congrArg (fun T : W →L[ℝ] ℝ => (C.D j y)⁻¹*T (C.Z j y)) z
  have zero : fderiv ℝ (fun _ : W => (1 : ℝ)) y = 0 := by simp
  beta_reduce at z'
  rw [zero,zero_apply,mul_zero,sum_apply,Finset.mul_sum] at z'
  rw [← z']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sum fun g _ => d i g,sum_apply,Finset.mul_sum,av_chart i j _ hy]
  exact Finset.sum_congr rfl fun g _ => (C.flow i j g (hχ i) hy).symm

/-- A divergence which is nonnegative vanishes. -/
theorem Current.vanish_aux (h : ∀ p, 0 ≤ C.f p) (p : X) : C.f p = 0 := by
  have sub : ∀ x, x ∉ closedBall (0 : W) 3 → x ∉ closedBall (0 : W) 2 := fun x hx h2 =>
    hx (closedBall_subset_closedBall (by norm_num) h2)
  have hχ : ∀ i, Bump (N.χ i) := fun i => ⟨N.χ_smooth i,fun x hx => N.χ_off i (sub x hx)⟩
  let k : N.ι → W → ℝ := fun i x => (C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x)
  have dχ : ∀ i x, x ∉ closedBall (0 : W) 3 → fderiv ℝ (N.χ i) x = 0 := fun i x hx => by
    rw [(N.χ_near i (sub x hx)).fderiv_eq]; simp
  have sχ : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (N.χ i)) := fun i =>
    (N.χ_smooth i).fderiv_right (by simp)
  have sk' : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (N.χ i) x (C.Z i x)) (ball 0 4) := fun i =>
    (sχ i).contDiffOn.clm_apply (C.sZ i)
  have bk : ∀ i, Bump (k i) := fun i => bump_of
    (((C.sD i).inv fun x hx => (C.pos i x hx).ne').mul (sk' i)) fun x hx => by
      change (C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x) = 0
      rw [dχ i x hx,zero_apply,mul_zero]
  have bZ : ∀ i, Bump (fun x => N.χ i x • C.Z i x) := fun i => bump_of
    ((N.χ_smooth i).contDiffOn.smul (C.sZ i)) fun x hx => by rw [(hχ i).2 x hx,zero_smul]
  have sf : ∀ i, ContDiffOn ℝ ∞ (fun x => trL W (fderiv ℝ (C.Z i) x)) (ball 0 4) := fun i =>
    (trL W).contDiff.comp_contDiffOn (smooth_fderiv isOpen_ball (C.sZ i))
  -- the divergence of the localized vector field
  have split : ∀ i x, trL W (fderiv ℝ (fun x => N.χ i x • C.Z i x) x) =
      N.χ i x*trL W (fderiv ℝ (C.Z i) x)+k i x*C.D i x := by
    intro i x
    by_cases hx : x ∈ closedBall (0 : W) 3
    · have hx' : x ∈ ball (0 : W) 4 := closedBall_subset_ball (by norm_num) hx
      have d₁ := ((N.χ_smooth i).contDiffAt (x := x)).differentiableAt (by simp)
      have d₂ := ((C.sZ i).contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
      rw [(d₁.hasFDerivAt.fun_smul d₂.hasFDerivAt).fderiv,map_add,map_smul,trL_rank,smul_eq_mul]
      have := (C.pos i x hx').ne'
      change _ = _+(C.D i x)⁻¹*fderiv ℝ (N.χ i) x (C.Z i x)*C.D i x
      field_simp
    · rw [((bZ i).off hx).fderiv_eq,(bk i).2 x hx,(hχ i).2 x hx]
      simp
  have i₁ : ∀ i, Integrable fun x => N.χ i x*trL W (fderiv ℝ (C.Z i) x) := fun i =>
    ((hχ i).times (sf i)).integrable
  have i₂ : ∀ i, Integrable fun x => k i x*C.D i x := fun i => ((bk i).times (C.sD i)).integrable
  have s₁ : ∀ i, ∫ x, N.χ i x*trL W (fderiv ℝ (C.Z i) x) = -∫ x, k i x*C.D i x := by
    intro i
    have h := (bZ i).divergence
    rw [integral_congr_ae (Eventually.of_forall (split i)),integral_add (i₁ i) (i₂ i)] at h
    linarith
  -- the boundary terms cancel
  have one : (fun _ : X => (1 : ℝ)) ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) :=
    ⟨fun i => contDiffOn_const,fun g p => rfl⟩
  have part : ∀ i, N.part i (fun _ : X => (1 : ℝ)) = N.χ i := fun i => funext fun x => by
    rw [Net.part,smul_eq_mul,mul_one]
  have unit : ∀ p, ∑ i, N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i (N.χ i) p = 1 := fun p => by
    have h := sum_part one p
    simp_rw [part] at h
    exact h
  have sm : ∀ (i j : N.ι) {u v : W → ℝ}, Bump u → Bump v →
      Integrable fun y => v y*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) i u (N.c j y)*C.D j y :=
    fun i j u v hu hv => ((hv.times ((av_mem hu).1 j)).times (C.sD j)).integrable
  have s₂ : ∑ j, ∫ y, k j y*C.D j y = 0 := by
    have e : ∀ j, ∫ y, k j y*C.D j y =
        ∑ i, ∫ x, N.χ i x*N.av (1 : Γ →* (ℝ →L[ℝ] ℝ)) j (k j) (N.c i x)*C.D i x := by
      intro j
      simp_rw [← C.unfold _ j (hχ _) (bk j)]
      rw [← integral_finsetSum _ fun i _ => sm i j (hχ i) (bk j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [← Finset.sum_mul,← Finset.mul_sum,unit,mul_one]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← integral_finsetSum _ fun j _ => sm j i (bk j) (hχ i)]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero' _ _)
    rw [← Finset.sum_mul,← Finset.mul_sum]
    by_cases hx : x ∈ ball (0 : W) 4
    · rw [C.sum_flow hχ i hx,mul_zero,zero_mul]; rfl
    · rw [(hχ i).2 x fun h3 => hx (closedBall_subset_ball (by norm_num) h3),zero_mul,zero_mul]; rfl
  -- all terms are nonnegative
  have nn : ∀ i x, 0 ≤ N.χ i x*trL W (fderiv ℝ (C.Z i) x) := by
    intro i x
    by_cases hx : x ∈ ball (0 : W) 4
    · rw [C.div i x hx]
      exact mul_nonneg (N.χ_nonneg i x) (mul_nonneg (C.pos i x hx).le (h _))
    · rw [(hχ i).2 x fun h3 => hx (closedBall_subset_ball (by norm_num) h3),zero_mul]
  have tot : ∑ i, ∫ x, N.χ i x*trL W (fderiv ℝ (C.Z i) x) = 0 := by
    simp_rw [s₁]
    rw [Finset.sum_neg_distrib,s₂,neg_zero]
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg (nn i)).mp tot
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have hx' : x ∈ ball (0 : W) 4 := ball_subset_ball (by norm_num) hx
  have ae := (integral_eq_zero_iff_of_nonneg (nn i) (i₁ i)).mp (each i (Finset.mem_univ i))
  have eq := (Continuous.ae_eq_iff_eq volume ((hχ i).times (sf i)).1.continuous
    continuous_zero).mp ae
  have z := congrFun eq x
  change N.χ i x*trL W (fderiv ℝ (C.Z i) x) = 0 at z
  have χ0 : N.χ i x ≠ 0 := by
    rw [χ,(bump₁ W).one_of_mem_closedBall (ball_subset_closedBall hx),one_mul]
    exact inv_ne_zero (zero_lt_one.trans_le (N.one_le_total _)).ne'
  rw [C.div i x hx'] at z
  rw [C.inv]
  exact ((mul_eq_zero.mp z).resolve_left χ0 |> mul_eq_zero.mp).resolve_left (C.pos i x hx').ne'

omit [MeasurableSpace W] [BorelSpace W] in
/-- An invariant one-form with nonnegative divergence has divergence zero. -/
theorem Current.vanish (h : ∀ p, 0 ≤ C.f p) (p : X) : C.f p = 0 := by
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  exact C.vanish_aux h p

end LeanK6.PeriodMaps.Harmonic.Elliptic.Net
end
