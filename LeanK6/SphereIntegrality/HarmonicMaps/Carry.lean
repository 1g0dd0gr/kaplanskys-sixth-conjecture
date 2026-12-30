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

public import LeanK6.SphereIntegrality.HarmonicMaps.Sheet
public import LeanK6.SphereIntegrality.HarmonicMaps.Reduce

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Local forms under isomorphisms and changes of coordinates -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module DirectSum Metric
open scoped ContDiff

section Act
variable {K : Type} [NormedField K] [IsUltrametricDist K] {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {n : ℕ}

theorem wnorm_push {J : Type} [Fintype J] (g : W ≃ₗ[K] W') (b : Basis J K W) (u : J → ℝ) (v : W') : wnorm (b.map g) u v = wnorm b u (g.symm v) := by
  unfold wnorm; simp

/-- The image of a norm under an isomorphism. -/
def Bld.act (g : W ≃ₗ[K] W') (x : Bld K W n) : Bld K W' n := ⟨fun v => x.val (g.symm v), by
  obtain ⟨b,u,h⟩ := x.2
  exact ⟨b.map g,u,funext fun v => by rw [h,wnorm_push]⟩⟩

theorem Bld.act_pt (g : W ≃ₗ[K] W') (b : Basis (Fin n) K W) (u : Fin n → ℝ) : Bld.act g (Bld.pt b u) = Bld.pt (b.map g) u :=
  Subtype.ext (funext fun v => (wnorm_push g b u v).symm)

theorem Bld.dist_act (g : W ≃ₗ[K] W') (x y : Bld K W n) : dist (Bld.act g x) (Bld.act g y) = dist x y := by
  obtain ⟨b,u,v,rfl,rfl⟩ := Bld.exists_common x y
  rw [Bld.act_pt,Bld.act_pt,Bld.dist_pt,Bld.dist_pt]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} {κ : ι → ℕ}

theorem internal_map (hV : IsInternal V) (g : W ≃ₗ[K] W') : IsInternal fun a => (V a).map (g : W →ₗ[K] W') := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hV ⊢
  refine ⟨?_,?_⟩
  · exact hV.1.map_orderIso (Submodule.orderIsoMapComap g)
  · rw [← Submodule.map_iSup,hV.2,Submodule.map_top,LinearMap.range_eq_top]; exact g.surjective

/-- The bases of the images of the blocks. -/
def mapB (g : W ≃ₗ[K] W') (β : ∀ a, Basis (Fin (κ a)) K (V a)) (a : ι) : Basis (Fin (κ a)) K ((V a).map (g : W →ₗ[K] W')) := (β a).map (g.submoduleMap (V a))

theorem along_act {hV : IsInternal V} (g : W ≃ₗ[K] W') {x : Bld K W n} (h : Along hV κ x) : Along (internal_map hV g) κ (Bld.act g x) := by
  obtain ⟨y,w,h⟩ := h
  refine ⟨mapB g y,w,funext fun v => ?_⟩
  change x.val (g.symm v) = _
  rw [h,← wnorm_push]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [Basis.map_apply,IsInternal.collectedBasis_coe,IsInternal.collectedBasis_coe]
  simp [mapB]

theorem bvol_act (g : W ≃ₗ[K] W') (β : ∀ a, Basis (Fin (κ a)) K (V a)) (x : Bld K W n) (a : ι) :
    bvol (mapB g β) (Bld.act g x).val a = bvol β x.val a := by
  have := lvol_map (g.submoduleMap (V a)) (β a) (fun v => (Bld.act g x).val v) (Bld.res (mapB g β a) (Bld.act g x)).2
  refine this.trans ?_
  rw [bvol]; congr 1
  funext v
  change x.val (g.symm (g v)) = _
  rw [g.symm_apply_apply]
end Act

section Forms
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {K : Type} [NormedField K] [IsUltrametricDist K] {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {n : ℕ}
  {u : E → Bld K W n} {y : E}

/-- The image of a local form under an isomorphism. -/
def Form.act (F : Form u y) (g : W ≃ₗ[K] W') : Form (fun x => Bld.act g (u x)) y where
  ι := F.ι
  V a := (F.V a).map (g : W →ₗ[K] W')
  hV := internal_map F.hV g
  κ := F.κ
  β := mapB g F.β
  along := F.along.mono fun x hx => along_act g hx
  near ε ε0 := by
    obtain ⟨r,r0,h⟩ := F.near ε ε0
    refine ⟨r,r0,fun x hx x' hx' => ?_⟩
    rw [Bld.dist_act]
    simp_rw [bvol_act]
    exact h x hx x' hx'
  smooth a := by simp_rw [bvol_act]; exact F.smooth a

theorem Form.act_S (F : Form u y) (g : W ≃ₗ[K] W') (a : F.ι) : (F.act g).S a = F.S a := funext fun x => bvol_act g F.β (u x) a

/-- A local form in other coordinates. -/
def Form.pull {φ : E' → E} {z : E'} (F : Form u y) (hφ : ContDiffAt ℝ ∞ φ z) (hz : φ z = y) : Form (fun x => u (φ x)) z where
  ι := F.ι
  V := F.V
  hV := F.hV
  κ := F.κ
  β := F.β
  along := by
    have c : Tendsto φ (𝓝 z) (𝓝 y) := hz ▸ hφ.continuousAt
    exact c.eventually F.along
  near ε ε0 := by
    obtain ⟨C,s,hs,hC⟩ := (hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    obtain ⟨r,r0,h⟩ := F.near (ε/(C+1)) (by positivity)
    obtain ⟨t,t0,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hφ.continuousAt.preimage_mem_nhds (by rw [hz]; exact ball_mem_nhds y r0)))
    refine ⟨t,t0,fun x hx x' hx' => (h _ (ht hx).2 _ (ht hx').2).trans (add_le_add le_rfl ?_)⟩
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := hC.dist_le_mul x (ht hx).1 x' (ht hx').1
    rw [dist_eq_norm,dist_eq_norm] at this
    calc ε/(C+1)*‖φ x-φ x'‖ ≤ ε/(C+1)*(C*‖x-x'‖) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε*‖x-x'‖*(C/(C+1)) := by ring
      _ ≤ ε*‖x-x'‖*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  smooth a := ContDiffAt.comp z (g := fun x => bvol F.β (u x).val a) (by rw [hz]; exact F.smooth a) hφ

/-- Local forms only depend on the germ. -/
def Form.congr {v : E → Bld K W n} (F : Form u y) (e : u =ᶠ[𝓝 y] v) : Form v y where
  ι := F.ι
  V := F.V
  hV := F.hV
  κ := F.κ
  β := F.β
  along := by filter_upwards [F.along,e] with x h₁ h₂; rw [← h₂]; exact h₁
  near ε ε0 := by
    obtain ⟨r,r0,h⟩ := F.near ε ε0
    obtain ⟨t,t0,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds y r0) e)
    refine ⟨t,t0,fun x hx x' hx' => ?_⟩
    rw [← (ht hx).2,← (ht hx').2]; exact h x (ht hx).1 x' (ht hx').1
  smooth a := (F.smooth a).congr_of_eventuallyEq (e.symm.mono fun x hx => by beta_reduce; rw [hx])

theorem Form.congr_S {v : E → Bld K W n} (F : Form u y) (e : u =ᶠ[𝓝 y] v) (a : F.ι) : (F.congr e).S a =ᶠ[𝓝 y] F.S a :=
  e.mono fun x hx => by change bvol F.β (v x).val a = bvol F.β (u x).val a; rw [hx]

/-- The multiplicities of a local form add up to the dimension. -/
theorem Form.card (F : Form u y) : ∑ a, F.κ a = n := by
  obtain ⟨b,-,-⟩ := (u y).2
  have h := (F.hV.collectedBasis F.β).indexEquiv b
  have := Fintype.card_congr h
  rwa [Fintype.card_sigma,Fintype.card_fin,sum_congr rfl fun a _ => Fintype.card_fin _] at this

/-- The volumes of the blocks have a constant sum when the volume is constant. -/
theorem along_sum {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Submodule K W} (hV : IsInternal V) {κ : ι → ℕ} (β : ∀ a, Basis (Fin (κ a)) K (V a))
    (b₀ : Basis (Fin n) K W) : ∃ C : ℝ, ∀ x : Bld K W n, Along hV κ x → ∑ a, bvol β x.val a = lvol b₀ x.val+C := by
  obtain ⟨C,hC⟩ := lvol_change b₀ (hV.collectedBasis β)
  refine ⟨C,fun x h => ?_⟩
  rw [← hC]
  obtain ⟨y,w,h⟩ := h
  rw [h]; exact vol_total hV β y w
end Forms
end HarmonicMaps
