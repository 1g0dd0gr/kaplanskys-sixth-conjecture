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

public import LeanK6.Rigidity.SphereActions.Proper
public import LeanK6.Rigidity.HarmonicForms.Projective

@[expose] public section

set_option autoImplicit false

/-! §4.1. The ratios of the roots are holomorphic maps to the Riemann
sphere in the root charts, and they are the components of an immersion,
since the coordinates of the chart are products and quotients of the
finite ratios. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open scoped ContDiff
open Harmonic Harmonic.Line
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

section Finite
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem her_unit {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : her (0,1) (lft x) = 1 := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z =>
    change (starRingEnd ℂ) 0*z+(starRingEnd ℂ) 1*1 = 1
    rw [map_zero,map_one]; ring

theorem her_infty : her (0,1) (lft OnePoint.infty) = 0 := by
  change (starRingEnd ℂ) 0*1+(starRingEnd ℂ) 1*0 = 0
  rw [map_zero]; ring

theorem chi_unit {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) : value x = -chi (0,1) x := by
  rw [chi,her_unit h,div_one]
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z =>
    change z = -(0*1-1*z)
    ring

/-- A function whose derivative in a given direction vanishes. -/
def Still (g : W → ℂ) (x v : W) : Prop := ∃ g' : W →L[ℂ] ℂ, HasFDerivAt g g' x ∧ g' v = 0

theorem Still.mul {g h : W → ℂ} {x v : W} (hg : Still g x v) (hh : Still h x v) :
    Still (fun x => g x*h x) x v := by
  obtain ⟨g',dg,g0⟩ := hg
  obtain ⟨h',dh,h0⟩ := hh
  refine ⟨_,dg.mul dh,?_⟩
  change g x*h' v+h x*g' v = 0
  rw [g0,h0]; ring

/-- The finite values of a map to the Riemann sphere with vanishing differential. -/
theorem value_still {f : W → OnePoint ℂ} {x v : W} (hf : Holo f x)
    (h : speed (lft (f x)) f x v = 0) (fin : f x ≠ OnePoint.infty) :
    Still (fun x => value (f x)) x v := by
  have o : her (0,1) (lft (f x)) ≠ 0 := by rw [her_unit fin]; exact one_ne_zero
  obtain ⟨θ,-,e⟩ := speed_change hf (u := 1) (by simp)
    (f' := f) (Eventually.of_forall fun x => (scale_one _).symm) (her_lft (f x)) o
  obtain ⟨s,hs⟩ := hf
  have near : ∀ᶠ x' in 𝓝 x, f x' ≠ OnePoint.infty := by
    filter_upwards [hs.near,hs.smooth.continuousAt.eventually
      ((her (0,1)).continuous.continuousAt.eventually_ne (hs.off_iff.mp o))] with x' h₁ h₂ h₃
    have := h₁.off_iff.mpr h₂
    rw [h₃] at this
    exact this her_infty
  have d := ((hs.chi_smooth o).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_,(d.neg).congr_of_eventuallyEq (by
    filter_upwards [near] with x' hx' using chi_unit hx'),?_⟩
  have k := e v
  rw [h,mul_zero,speed_apply] at k
  have z : fderiv ℂ (fun x => chi (0,1) (f x)) x v = 0 := by
    refine (mul_eq_zero.mp k).resolve_left (inv_ne_zero ?_)
    have : (0 : ℝ) < 1+‖chi (0,1) (f x)‖^2 := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  change -(fderiv ℂ (fun x => chi (0,1) (f x)) x v) = 0
  rw [z,neg_zero]
end Finite

namespace Frame
variable {n r : ℕ} {c : Frame n r} {x : Fin n → ℂ} (hx : c.extend x ∈ c.domain)
include hx

theorem near_domain [NeZero r] : ∀ᶠ x' in 𝓝 x, c.extend x' ∈ c.domain :=
  c.extend_contDiff.continuous.continuousAt.eventually (c.domain_open.mem_nhds hx)

/-- The ratios are holomorphic maps to the Riemann sphere. -/
theorem point_holo [NeZero r] (i j k : Fin (n+2)) :
    Holo (fun x => c.point (c.extend x) i j k) x := by
  by_cases h : i = j ∨ i = k
  · exact (holo_const ((0 : ℂ) : OnePoint ℂ) x).congr
      (Eventually.of_forall fun x => ite_eq_left h)
  · have h' := h
    push Not at h'
    refine ⟨fun x => (c.size (min i (min j k)) (max i (max j k)) (min i j) (max i j) (c.extend x),
      c.size (min i (min j k)) (max i (max j k)) (min i k) (max i k) (c.extend x)),⟨?_,?_,?_⟩⟩
    · exact ((size_contDiffAt hx _ _ (min_lt_max' h'.1)).comp x c.extend_contDiff.contDiffAt).prodMk
        ((size_contDiffAt hx _ _ (min_lt_max' h'.2)).comp x c.extend_contDiff.contDiffAt)
    · intro e
      rcases point_or hx h'.1 h'.2 with a | a
      · exact a (congrArg Prod.fst e)
      · exact a (congrArg Prod.snd e)
    · exact Eventually.of_forall fun x => ite_eq_right h

/-- The ratios separate the tangent vectors. -/
theorem point_immersed [NeZero r] (v₀ : Stable (n+2) r) (v : Fin n → ℂ)
    (h : ∀ i j k, speed (lft (c.point (c.extend x) i j k)) (fun x => c.point (c.extend x) i j k) x v = 0) :
    v = 0 := by
  funext a
  let a' := c.peak.succAbove a
  have ne : a' ≠ c.peak := Fin.succAbove_ne _ _
  have proper := point_proper hx
  have still (k : Fin (n+1)) (hk : k ∈ gaps (c.left a') (c.right a')) :
      Still (fun x => share (c.point (c.extend x)) (c.left a') (c.right a') k) x v := by
    rw [mem_gaps] at hk
    have h₁ : c.left a' ≤ k.castSucc := hk.1
    have h₂ : k.succ ≤ c.right a' := hk.2
    have h₃ : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
    exact (value_still (point_holo hx _ _ _) (h _ _ _) (proper _ _ _ h₃ h₂).1).mul
      (value_still (point_holo hx _ _ _) (h _ _ _) (proper _ _ _ h₁ (h₃.trans h₂)).2)
  have rel {x' : Fin n → ℂ} (hx' : c.extend x' ∈ c.domain) :
      share (c.point (c.extend x')) (c.left a') (c.right a') (c.parent a') ≠ 0 ∧
      x' a*share (c.point (c.extend x')) (c.left a') (c.right a') (c.parent a') =
        share (c.point (c.extend x')) (c.left a') (c.right a') a' := by
    have r₁ := share_ne (sphere_region v₀ hx') (c.left_lt a')
    rw [c.span_top ne,sphere_val v₀ hx'] at r₁
    have r₂ := coord_sphere v₀ hx' ne
    rw [sphere_val v₀ hx',coord,ite_eq_right ne,c.extend_apply] at r₂
    exact ⟨r₁,by rw [← r₂,div_mul_cancel₀ _ r₁]⟩
  obtain ⟨g₁,d₁,z₁⟩ := still _ (c.parent_span a')
  obtain ⟨g₂,d₂,z₂⟩ := still _ (c.self_span a')
  have d₃ := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a).hasFDerivAt
    (x := x)).mul d₁
  have e := d₃.unique (d₂.congr_of_eventuallyEq (by
    filter_upwards [near_domain hx] with x' hx' using (rel hx').2))
  have k := congrArg (fun l : (Fin n → ℂ) →L[ℂ] ℂ => l v) e
  change x a*g₁ v+share (c.point (c.extend x)) (c.left a') (c.right a') (c.parent a')*v a = g₂ v at k
  rw [z₁,z₂,mul_zero,zero_add] at k
  exact (mul_eq_zero.mp k).resolve_left (rel hx).1
end Frame

section Slopes
variable {m r : ℕ} [NeZero r]

/-- A ratio of the roots of a labelled sphere. -/
def slope (i : Fin m × Fin m × Fin m) (p : Labelled m r) : OnePoint ℂ := p.proj.val i.1 i.2.1 i.2.2

variable (r) in
/-- The braids permute the ratios up to rotations. -/
theorem slope_braid (b : Disk m) : ∃ (σ : Equiv.Perm (Fin m × Fin m × Fin m))
    (u : Fin m × Fin m × Fin m → ℂˣ), (∀ i, ‖(u i : ℂ)‖ = 1) ∧ ∀ i (y : Stable m r),
      (b • y).val i.1 i.2.1 i.2.2 = scale (u i) (y.val (σ i).1 (σ i).2.1 (σ i).2.2) := by
  let π := (windings m b).right⁻¹
  refine ⟨Equiv.prodCongr π (Equiv.prodCongr π π),fun i =>
    turn r ^ total (windings m b).left.toAdd i.1 i.2.1 *
      (turn r ^ total (windings m b).left.toAdd i.1 i.2.2)⁻¹,fun i => ?_,fun i y => rfl⟩
  rw [Units.val_mul,Units.val_inv_eq_inv_val,norm_mul,norm_inv]
  have norm (k : ℤ) : ‖((turn r ^ k : ℂˣ) : ℂ)‖ = 1 := turn_norm k
  rw [norm,norm]; norm_num

variable {n : ℕ}

theorem exists_slopes (p : Labelled (n+2) r) :
    ∃ e : OpenPartialHomeomorph (Labelled (n+2) r) (Fin n → ℂ), p ∈ e.source ∧
      (∀ z ∈ e.target, ∀ i, Holo (fun z => slope i (e.symm z)) z) ∧
        ∀ v, (∀ i, speed (lft (slope i p)) (fun z => slope i (e.symm z)) (e p) v = 0) → v = 0 := by
  obtain ⟨b,hb⟩ := exists_planar p.proj
  obtain ⟨c,hc⟩ := exists_frame (proper_of_planar hb)
  obtain ⟨e₁,h₁,eq⟩ := (Labelled.isCoveringMap (m := n+2) (r := r)).isLocalHomeomorph p
  let e₂ := moved b c p.proj
  let e := e₁.trans e₂
  obtain ⟨σ,u,hu,mv⟩ := slope_braid r b⁻¹
  have src : p ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨h₁,?_⟩
    change e₁ p ∈ e₂.source
    rw [← eq]; exact hc
  have tar {z : Fin n → ℂ} (hz : z ∈ e.target) : c.extend z ∈ c.domain ∧
      ∀ i, slope i (e.symm z) = scale (u i)
        (c.point (c.extend z) (σ i).1 (σ i).2.1 (σ i).2.2) := by
    rw [OpenPartialHomeomorph.trans_target] at hz
    have d : c.extend z ∈ c.domain := hz.1
    refine ⟨d,fun i => ?_⟩
    have q : (e.symm z).proj = b⁻¹ • c.sphere p.proj (c.extend z) :=
      (congrFun eq (e₁.symm (e₂.symm z))).trans (e₁.right_inv hz.2)
    rw [slope,q,mv i,Frame.sphere_val p.proj d]
  have near {z : Fin n → ℂ} (hz : z ∈ e.target) (i) : (fun z => slope i (e.symm z)) =ᶠ[𝓝 z]
      fun z => scale (u i) (c.point (c.extend z) (σ i).1 (σ i).2.1 (σ i).2.2) := by
    filter_upwards [e.open_target.mem_nhds hz] with z' hz' using (tar hz').2 i
  have holo : ∀ z ∈ e.target, ∀ i, Holo (fun z => slope i (e.symm z)) z := fun z hz i =>
    ((Frame.point_holo (tar hz).1 _ _ _).scale (u i)).congr (near hz i)
  refine ⟨e,src,holo,fun v hv => ?_⟩
  have te := e.map_source src
  have back : e.symm (e p) = p := e.left_inv src
  refine Frame.point_immersed (tar te).1 p.proj v fun i j k => ?_
  let i' := σ.symm (i,j,k)
  have hi : σ i' = (i,j,k) := σ.apply_symm_apply _
  have ev : (fun z => c.point (c.extend z) i j k) =ᶠ[𝓝 (e p)]
      fun z => scale (u i')⁻¹ (slope i' (e.symm z)) := by
    filter_upwards [near te i'] with z hz
    rw [hz,hi,← scale_mul,inv_mul_cancel,scale_one]
  obtain ⟨θ,-,eθ⟩ := speed_change (holo _ te i') (u := (u i')⁻¹) (by
    rw [Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]) ev (a := lft (slope i' p))
    (by rw [back]; exact her_lft _) (her_lft _)
  rw [eθ,hv i',mul_zero]

/-- The ratios of the roots define an immersion of the space of labelled
stable spheres. -/
def immersed (hm : 2 ≤ m) : Immersed (Labelled m r) where
  I := Fin m × Fin m × Fin m
  y := slope
  n := m-2
  chart := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact exists_slopes
end Slopes

end LeanK6.PeriodMaps.Spheres
end
