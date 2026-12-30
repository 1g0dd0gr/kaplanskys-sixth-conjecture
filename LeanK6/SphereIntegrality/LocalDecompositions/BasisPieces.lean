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
public import LeanK6.SphereIntegrality.WeightProfiles.Resonant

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
open Module Finset
variable {K W : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W]
  {n : ℕ}

namespace Pieces

variable (b : Basis (Fin n) K W)

def axes : Pieces K W (Fin n) where
  atIndex i := (b.coord i).smulRight (b i)
  idem i v := by simp [Basis.coord_apply]
  disj := by
    intro i j h v
    simp [Basis.coord_apply,h]
  total v := b.sum_repr v

omit [IsUltrametricDist K] in
theorem axes_apply (i : Fin n) (v : W) :
    (axes b).atIndex i v = (b.repr v i) • b i := rfl

omit [IsUltrametricDist K] in
theorem axes_full : (axes b).Full := by
  intro i
  exact ⟨b i,⟨b i,by simp [axes_apply]⟩,b.ne_zero i⟩

omit [IsUltrametricDist K] in
theorem axes_mass (i : Fin n) : (axes b).mass i = 1 := by
  have e : (axes b).space i = Submodule.span K {b i} := by
    ext v
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨x,h⟩ => ⟨b.repr x i,h⟩,fun ⟨a,h⟩ => ⟨a • b i,by simpa [axes_apply] using h⟩⟩
  rw [mass,e,finrank_span_singleton (b.ne_zero i)]

theorem axes_ortho {N : Bld K W n} {f : Fin n → ℝ} (e : N.val = wnorm b f) :
    (axes b).Ortho N := by
  intro i u
  rw [axes_apply,mag_smul,e,wnorm_basis]
  exact coord_le b f u i

theorem axes_log {N : Bld K W n} {f : Fin n → ℝ} (e : N.val = wnorm b f)
    (i : Fin n) {u : W} (h : u ∈ (axes b).space i) (k : u ≠ 0) :
    logN N u = Real.log ‖b.repr u i‖ + f i := by
  have c : b.repr u i ≠ 0 := fun z => k (by rw [← (axes b).fixed h,axes_apply,z,zero_smul])
  unfold logN
  conv_lhs => rw [← (axes b).fixed h,axes_apply,mag_smul,e,wnorm_basis,
    Real.log_mul (norm_ne_zero_iff.mpr c) (Real.exp_pos _).ne',Real.log_exp]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : E → Bld K W n} {z : E} {f : Fin n → E → ℂ}

theorem axes_strict (s : ∀ i, HoloAt (f i) z)
    (h : ∀ᶠ y in 𝓝 z, (F y).val = wnorm b fun i => (f i y).re) :
    (axes b).Strict F z
      (fun i => Complex.reCLM.comp ((fderiv ℂ (f i) z).restrictScalars ℝ)) := by
  intro ε e
  have d (i : Fin n) : HasStrictFDerivAt (fun y => (f i y).re)
      (Complex.reCLM.comp ((fderiv ℂ (f i) z).restrictScalars ℝ)) z :=
    (Complex.reCLM.contDiff.contDiffAt.comp z
      ((s i).contDiffAt.restrict_scalars ℝ)).hasStrictFDerivAt
      (fderiv_re (s i).differentiableAt) two_ne_zero
  obtain ⟨U,u,k⟩ := square_nhds (eventually_all.mpr fun i => strict_estimate (d i) e)
  refine ⟨_,inter_mem u h,fun _ l => axes_ortho _ l.2,?_⟩
  intro y hy w hw i v m q
  rw [axes_log b hy.2 i m q,axes_log b hw.2 i m q,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  exact k y hy.1 w hw.1 i

end Pieces

end Tilt
end SphereIntegrality
end
