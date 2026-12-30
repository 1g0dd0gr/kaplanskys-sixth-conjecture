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

public import LeanK6.Rigidity.SphereActions.Atlas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

set_option autoImplicit false

/-! §4.1. The atlas of the compact space of stable spheres. A braid moves
every stable sphere to one whose clusters are intervals, since this holds
for the open spheres and there are finitely many permutations. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Finset
open scoped Manifold ContDiff
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

section Branches
variable (r : ℕ) [NeZero r]

/-- A branch of the r-th root near a nonzero number. -/
theorem exists_branch {w : ℂ} (hw : w ≠ 0) : ∃ e : OpenPartialHomeomorph ℂ ℂ,
    (∀ z, e z = z ^ r) ∧ w ∈ e.source ∧ (0 : ℂ) ∉ e.source ∧
      ∀ z ∈ e.target, ContDiffAt ℂ ⊤ e.symm z := by
  have nz {z : ℂ} (h : z ≠ 0) : (r : ℂ) * z ^ (r-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r)) (pow_ne_zero _ h)
  have hf (z : ℂ) : ContDiffAt ℂ ⊤ (fun z : ℂ => z ^ r) z := (contDiff_id.pow r).contDiffAt
  let e₀ := (hf w).toOpenPartialHomeomorph (fun z : ℂ => z ^ r)
    ((hasDerivAt_pow r w).hasFDerivAt_equiv (nz hw)) (by simp)
  let e := e₀.restrOpen {0}ᶜ isOpen_compl_singleton
  have src : e.source = e₀.source ∩ {0}ᶜ := e₀.restrOpen_source _ _
  refine ⟨e,fun z => rfl,?_,?_,fun z hz => ?_⟩
  · rw [src]
    exact ⟨(hf w).mem_toOpenPartialHomeomorph_source _ _,hw⟩
  · rw [src]
    rintro ⟨-,h⟩
    exact h rfl
  · have m := e.map_target hz
    rw [src] at m
    exact e.contDiffAt_symm_deriv (nz m.2) hz (hasDerivAt_pow r _) (hf _)

end Branches

section Cover
variable {n r : ℕ} [NeZero r]

theorem exists_frame {v : Stable (n+2) r} (hv : Proper v.val) : ∃ c : Frame n r, v ∈ c.region := by
  classical
  let w (i j : Fin (n+2)) : ℂ := if i < j then (share v.val i j (top (order v.val) i j))⁻¹ else 1
  have hw (i j : Fin (n+2)) : w i j ≠ 0 := by
    by_cases h : i < j
    · rw [show w i j = _ from ite_eq_left h]
      exact inv_ne_zero (share_top hv h)
    · rw [show w i j = _ from ite_eq_right h]
      exact one_ne_zero
  choose e h₁ h₂ h₃ h₄ using fun i j => exists_branch r (hw i j)
  refine ⟨⟨order v.val,order_injective _,e,h₁,h₃,fun k => ?_,h₄⟩,hv,fun i j h => ?_⟩
  · have h : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have tk : top (order v.val) k.castSucc k.succ = k := by
      refine top_eq h (order_injective _) (mem_gaps.mpr ⟨le_rfl,Nat.lt_succ_self _⟩) ?_
      intro l hl
      rw [mem_gaps,Fin.val_castSucc,Fin.val_succ] at hl
      rw [show l = k from Fin.ext (by omega)]
    have : w k.castSucc k.succ = 1 := by
      rw [show w k.castSucc k.succ = _ from ite_eq_left h,tk]
      change (part v.val k.castSucc k.succ k.castSucc k.succ)⁻¹ = 1
      rw [part_self hv h,inv_one]
    rw [← this]
    exact h₂ _ _
  · have : w i j = (share v.val i j (top (order v.val) i j))⁻¹ := ite_eq_left h
    change (share v.val i j (top (order v.val) i j))⁻¹ ∈ (e i j).source
    rw [← this]
    exact h₂ i j

/-- Every permutation of the marks comes from a braid. -/
theorem exists_braid (σ : Equiv.Perm (Fin (n+2))) :
    ∃ b : Disk (n+2), (windings (n+2) b).right = σ := by
  have h : σ ∈ Submonoid.closure
      (Set.range fun i : Fin (n+1) => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨gen (n+2) i.val,?_⟩
    rw [windings_gen,crossing,dite_eq_left (show i.val+1 < n+2 by omega)]
    rfl
  | one => exact ⟨1,by rw [map_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a*b,by rw [map_mul,SemidirectProduct.mul_right]⟩

omit [NeZero r] in
theorem turn_norm (k : ℤ) : ‖((turn r ^ k : ℂˣ) : ℂ)‖ = 1 := by
  have h : ‖((turn r : ℂˣ) : ℂ)‖ = 1 := by
    rw [turn,Units.val_mk0,show (Real.pi * Complex.I / r : ℂ) = ((Real.pi / r : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Units.val_zpow_eq_zpow_val,norm_zpow,h,one_zpow]

theorem smul_toStable (b : Disk (n+2)) (u : Roots (n+2) r) :
    b • u.toStable = (u.move r (windings _ b) (honest_windings b)).toStable :=
  Subtype.ext (u.move_ratio r _ _).symm

theorem exists_planar_open (u : Roots (n+2) r) :
    ∃ σ : Equiv.Perm (Fin (n+2)), ∀ b : Disk (n+2), (windings (n+2) b).right = σ⁻¹ →
      (b • u.toStable).val ∈ planar (n+2) := by
  obtain ⟨σ,hσ⟩ := exists_order u.mark
  refine ⟨σ,fun b hb => ?_⟩
  rw [smul_toStable]
  have hr : r ≠ 0 := NeZero.ne r
  have hi (i : Fin (n+2)) : (windings (n+2) b).right⁻¹ i = σ i := by rw [hb,inv_inv]
  have size (i j : Fin (n+2)) :
      ‖(u.move r (windings _ b) (honest_windings b)).w i j‖ = ‖u.w (σ i) (σ j)‖ := by
    change ‖((turn r ^ total _ i j : ℂˣ) : ℂ) * u.w ((windings (n+2) b).right⁻¹ i)
      ((windings (n+2) b).right⁻¹ j)‖ = _
    rw [norm_mul,turn_norm,one_mul,hi,hi]
  have bound {a b' c d : Fin (n+2)} (h : dist (u.mark (σ a)) (u.mark (σ b')) ≤
      (n+2 : ℕ) * dist (u.mark (σ c)) (u.mark (σ d))) :
      ‖(u.move r (windings _ b) (honest_windings b)).w a b' /
        (u.move r (windings _ b) (honest_windings b)).w c d‖ ≤ (n+2 : ℕ) := by
    rw [norm_div,size,size]
    rw [u.dist_mark,u.dist_mark] at h
    rcases (norm_nonneg (u.w (σ c) (σ d))).eq_or_lt with e | e
    · rw [← e,div_zero]
      positivity
    · refine le_of_pow_le (by positivity) hr (by omega) ?_
      rw [div_pow,div_le_iff₀ (pow_pos e r)]
      exact h
  intro i k j hk hj
  obtain ⟨h₁,h₂⟩ := hσ i k j hk hj
  constructor
  · exact ⟨_,mem_closedBall_zero_iff.mpr (bound h₁),rfl⟩
  · rw [dist_comm (u.mark (σ k)),dist_comm (u.mark (σ i))] at h₂
    exact ⟨_,mem_closedBall_zero_iff.mpr (bound h₂),rfl⟩

/-- A braid makes the clusters of a stable sphere intervals. -/
theorem exists_planar (y : Stable (n+2) r) : ∃ b : Disk (n+2), (b • y).val ∈ planar (n+2) := by
  choose β hβ using exists_braid (n := n)
  let S : Set (Stable (n+2) r) := ⋃ σ, {y | (β σ • y).val ∈ planar (n+2)}
  have cl : IsClosed S := isClosed_iUnion_of_finite fun σ =>
    planar_closed.preimage (continuous_subtypeVal.comp (continuous_const_smul (β σ)))
  have all : closure S = Set.univ := by
    refine (dense_open.mono ?_).closure_eq
    rintro _ ⟨u,rfl⟩
    obtain ⟨σ,hσ⟩ := exists_planar_open u
    exact Set.mem_iUnion.mpr ⟨σ⁻¹,hσ _ (hβ _)⟩
  rw [cl.closure_eq] at all
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp (all.symm ▸ Set.mem_univ y : y ∈ S)
  exact ⟨β σ,hσ⟩

/-- A root chart after a braid. -/
def moved (b : Disk (n+2)) (c : Frame n r) (v₀ : Stable (n+2) r) :
    OpenPartialHomeomorph (Stable (n+2) r) (Fin n → ℂ) :=
  (Homeomorph.smul b).transOpenPartialHomeomorph (c.chart v₀)

theorem exists_moved (y : Stable (n+2) r) :
    ∃ e : OpenPartialHomeomorph (Stable (n+2) r) (Fin n → ℂ),
      (∃ b c v₀, e = moved b c v₀) ∧ y ∈ e.source := by
  obtain ⟨b,hb⟩ := exists_planar y
  obtain ⟨c,hc⟩ := exists_frame (proper_of_planar hb)
  exact ⟨moved b c y,⟨b,c,y,rfl⟩,hc⟩

instance chartedSpace : ChartedSpace (Fin n → ℂ) (Stable (n+2) r) where
  atlas := {e | ∃ b c v₀, e = moved b c v₀}
  chartAt y := (exists_moved y).choose
  mem_chart_source y := (exists_moved y).choose_spec.2
  chart_mem_atlas y := (exists_moved y).choose_spec.1

theorem scale_infinite (c : ℂˣ) (x : OnePoint ℂ) (h : scale c x ≠ OnePoint.infty) :
    x ≠ OnePoint.infty := by
  rintro rfl
  exact h rfl

theorem value_scale (c : ℂˣ) {x : OnePoint ℂ} (h : x ≠ OnePoint.infty) :
    value (scale c x) = c * value x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

/-- The finite ratios of a moved sphere are holomorphic in the coordinates. -/
theorem smul_value_contDiffAt (g : Disk (n+2)) (c : Frame n r) (v₀ : Stable (n+2) r)
    {x : Fin n → ℂ} (hx : c.extend x ∈ c.domain) {i j k : Fin (n+2)}
    (h : (g • c.sphere v₀ (c.extend x)).val i j k ≠ OnePoint.infty) :
    ContDiffAt ℂ ⊤ (fun x => value ((g • c.sphere v₀ (c.extend x)).val i j k)) x := by
  let u : ℂˣ := turn r ^ total (windings (n+2) g).left.toAdd i j *
    (turn r ^ total (windings (n+2) g).left.toAdd i k)⁻¹
  let i' := (windings (n+2) g).right⁻¹ i
  let j' := (windings (n+2) g).right⁻¹ j
  let k' := (windings (n+2) g).right⁻¹ k
  have form (y : Stable (n+2) r) : (g • y).val i j k = scale u (y.val i' j' k') := rfl
  rw [form] at h
  have fin := scale_infinite _ _ h
  rw [Frame.sphere_val v₀ hx] at fin
  have near : ∀ᶠ x' in 𝓝 x, c.extend x' ∈ c.domain :=
    c.extend_contDiff.continuous.continuousAt.eventually (c.domain_open.mem_nhds hx)
  have near' : ∀ᶠ x' in 𝓝 x, c.point (c.extend x') i' j' k' ≠ OnePoint.infty := by
    have q : ContinuousAt (fun x' => c.point (c.extend x') i' j' k') x :=
      (continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp
        (ContinuousAt.comp (g := c.point) (Frame.point_continuousAt hx)
          c.extend_contDiff.continuous.continuousAt) i') j') k')
    exact q.eventually (isOpen_compl_singleton.mem_nhds fin)
  have ev : (fun x' => value ((g • c.sphere v₀ (c.extend x')).val i j k)) =ᶠ[𝓝 x]
      fun x' => (u : ℂ) * value (c.point (c.extend x') i' j' k') := by
    filter_upwards [near,near'] with x' h₁ h₂
    rw [form,Frame.sphere_val v₀ h₁,value_scale _ h₂]
  refine ContDiffAt.congr_of_eventuallyEq ?_ ev
  exact contDiffAt_const.mul ((Frame.value_contDiffAt hx fin).comp x c.extend_contDiff.contDiffAt)

theorem smul_share_contDiffAt (g : Disk (n+2)) (c : Frame n r) (v₀ : Stable (n+2) r)
    {x : Fin n → ℂ} (hx : c.extend x ∈ c.domain) {i j : Fin (n+2)} {k : Fin (n+1)}
    (h : Proper (g • c.sphere v₀ (c.extend x)).val) (hk : k ∈ gaps i j) :
    ContDiffAt ℂ ⊤ (fun x => share (g • c.sphere v₀ (c.extend x)).val i j k) x := by
  rw [mem_gaps] at hk
  have h₁ : i ≤ k.castSucc := hk.1
  have h₂ : k.succ ≤ j := hk.2
  have h₃ : k.castSucc ≤ k.succ := Fin.castSucc_lt_succ.le
  exact (smul_value_contDiffAt g c v₀ hx (h _ _ _ h₃ h₂).1).mul
    (smul_value_contDiffAt g c v₀ hx (h _ _ _ h₁ (h₃.trans h₂)).2)

/-- The changes of coordinates are holomorphic. -/
theorem change_contDiffAt (g : Disk (n+2)) (c c' : Frame n r) (v₀ v₁ : Stable (n+2) r)
    {x : Fin n → ℂ} (hx : c.extend x ∈ c.domain)
    (h : g • c.sphere v₀ (c.extend x) ∈ c'.region) :
    ContDiffAt ℂ ⊤ (fun x => c'.chart v₁ (g • c.sphere v₀ (c.extend x))) x := by
  refine contDiffAt_pi.mpr fun a => ?_
  have ne : c'.peak.succAbove a ≠ c'.peak := Fin.succAbove_ne _ _
  have e : (fun x => c'.chart v₁ (g • c.sphere v₀ (c.extend x)) a) = fun x =>
      share (g • c.sphere v₀ (c.extend x)).val (c'.left (c'.peak.succAbove a))
          (c'.right (c'.peak.succAbove a)) (c'.peak.succAbove a) /
        share (g • c.sphere v₀ (c.extend x)).val (c'.left (c'.peak.succAbove a))
          (c'.right (c'.peak.succAbove a)) (c'.parent (c'.peak.succAbove a)) :=
    funext fun x => ite_eq_right ne
  rw [e]
  refine (smul_share_contDiffAt g c v₀ hx h.1 (c'.self_span _)).div
    (smul_share_contDiffAt g c v₀ hx h.1 (c'.parent_span _)) ?_
  rw [← c'.span_top ne]
  exact Frame.share_ne h (c'.left_lt _)

instance isManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) ⊤ (Stable (n+2) r) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨b,c,v₀,rfl⟩ ⟨b',c',v₁,rfl⟩ x hx
  have hx' : c.extend x ∈ c.domain := hx.1.1
  have e (x : Fin n → ℂ) : b' • (b⁻¹ • c.sphere v₀ (c.extend x)) =
      (b' * b⁻¹) • c.sphere v₀ (c.extend x) := (mul_smul _ _ _).symm
  have h : (b' * b⁻¹) • c.sphere v₀ (c.extend x) ∈ c'.region := by
    rw [← e]
    exact hx.1.2
  refine ((change_contDiffAt (b' * b⁻¹) c c' v₀ v₁ hx' h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ?_)).contDiffWithinAt
  change c'.chart v₁ (b' • (b⁻¹ • c.sphere v₀ (c.extend x))) = _
  rw [e]

end Cover

end LeanK6.PeriodMaps.Spheres
end
