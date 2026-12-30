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
public import LeanK6.SphereIntegrality.PeriodicWeights.Weights

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Module HarmonicMaps Finset Metric
open scoped ContDiff
variable {K W E : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {F : E → Bld K W n} {x : E}

theorem log_unit (N : Bld K W n) (b : Basis (Fin n) K W) {u : W} (p : u ≠ 0) :
    Real.log ((Bld.unit b N).val u) = logN N u - (n:ℝ)⁻¹ * lvol b N.val := by
  change Real.log (Real.exp (-(lvol b N.val / n)) * N.val u) = Real.log _ - _
  rw [Real.log_mul (Real.exp_pos _).ne' (mag_pos _ p).ne',Real.log_exp,div_eq_mul_inv]
  ring

namespace Block
variable (f : Form F x)

def normalized (a : f.ι) (z : E) :=
  Bld.unit (f.β a) (Bld.res (f.β a) (F z))

theorem log_control (a : f.ι) (z y : E) {u : W} (m : u ∈ f.V a) (p : u ≠ 0) :
    |logN (F z) u - logN (F y) u - (f.κ a:ℝ)⁻¹ * (f.S a z - f.S a y)| ≤
      dist (normalized f a z) (normalized f a y) := by
  have l := Bld.log_lip (normalized f a z) (normalized f a y)
    (show (⟨u,m⟩ : f.V a) ≠ 0 from fun q => p (congrArg Subtype.val q))
  have e : (⟨u,m⟩ : f.V a) ≠ 0 := fun q => p (congrArg Subtype.val q)
  rw [Real.dist_eq,normalized,normalized,log_unit _ _ e,log_unit _ _ e] at l
  rw [mul_sub,← sub_sub_sub_comm]
  exact l

theorem control {δ : ℝ} (p : 0 < δ) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ a,
      dist (normalized f a y) (normalized f a z) ≤ δ*‖y-z‖ := by
  obtain ⟨r,g,h⟩ := f.near δ p
  refine ⟨_,inter_mem (ball_mem_nhds x g) f.along,fun y hy z hz a => ?_⟩
  have k := h y hy.1 z hz.1
  rw [dist_blocks f.hV f.β hy.2 hz.2] at k
  have eq (i : f.ι) :
      dist (Bld.res (f.β i) (F y)) (Bld.res (f.β i) (F z)) ^ 2 =
      dist (normalized f i y) (normalized f i z)^2 +
        (f.κ i:ℝ)⁻¹*(bvol f.β (F y).val i-bvol f.β (F z).val i)^2 :=
    dist_unit _ _ _
  simp only [eq,sum_add_distrib] at k
  have t := single_le_sum (f := fun i => dist (normalized f i y) (normalized f i z)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  exact (abs_le_of_sq_le_sq' (t.trans (by linarith only [k])) (by positivity)).2

theorem strict : (Pieces.ofInternal f.hV).Strict F x (fun a => f.wt a x) := by
  intro ε e
  have hp := half_pos e
  obtain ⟨U,u,b⟩ := control f hp
  have d (a : f.ι) : HasStrictFDerivAt (fun z => (f.κ a : ℝ)⁻¹ * f.S a z) (f.wt a x) x := by
    have s : ContDiffAt ℝ ∞ (f.S a) x := f.smooth a
    exact (s.hasStrictFDerivAt (f.diff.self_of_nhds a) (by simp)).const_smul (f.κ a:ℝ)⁻¹
  obtain ⟨V,v,t⟩ := square_nhds (eventually_all.mpr fun a => strict_estimate (d a) hp)
  refine ⟨_,inter_mem u (inter_mem v f.along),⟨fun y hy =>
    Pieces.ortho_of_along f.β hy.2.2,?_⟩⟩
  intro y hy z hz a w m ne
  rw [Pieces.ofInternal_space] at m
  have q := t y hy.2.1 z hz.2.1 a
  rw [Real.norm_eq_abs,← mul_sub] at q
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((log_control f a y z m ne).trans (b y hy.1 z hz.1 a)) q).trans_eq (by ring))

end Block

end Tilt
end SphereIntegrality
end
