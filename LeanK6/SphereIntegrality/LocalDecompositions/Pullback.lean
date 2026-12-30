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
public import LeanK6.SphereIntegrality.LocalDecompositions.Refine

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
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q : Pieces K W ι} {N M : Bld K W n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Bld K W n} {α : ι → Covec E} {x : E} {U : Set E} {ε : ℝ}

theorem strict_lip {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {d : E →L[ℝ] Y} (h : HasStrictFDerivAt f d x) :
    ∀ᶠ z in 𝓝 (x,x), ‖f z.1 - f z.2‖ ≤ (‖d‖+1)*‖z.1-z.2‖ := by
  filter_upwards [strict_estimate h one_pos] with z hz
  have q := (norm_sub_norm_le _ _).trans hz
  linarith only [q,d.le_opNorm (z.1-z.2)]

namespace Pieces

omit [IsUltrametricDist K] in
theorem Strict.pull {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → E} {y : Y} {d : Y →L[ℝ] E}
    (h : D.Strict F (f y) α) (k : HasStrictFDerivAt f d y) :
    D.Strict (F ∘ f) y (fun i => (α i).comp d) := by
  intro ε e
  have p := half_pos e
  have s (i : ι) : ∀ᶠ z in 𝓝 (y,y),
      ‖α i (f z.1) - α i (f z.2) - α i (d (z.1-z.2))‖ ≤ ε/2*‖z.1-z.2‖ :=
    strict_estimate ((α i).hasStrictFDerivAt.comp _ k) p
  obtain ⟨V,v,b⟩ := square_nhds ((strict_lip k).and (eventually_all.mpr s))
  have a : 0 < ‖d‖+1 := by positivity
  obtain ⟨U,u,g⟩ := h _ (div_pos p a)
  refine ⟨_,inter_mem v (k.continuousAt.eventually u),
    ⟨fun _ x => g.ortho _ x.2,?_⟩⟩
  intro z hz w hw i r hr nr
  obtain ⟨c,q⟩ := b z hz.1 w hw.1
  have t := (g.est _ hz.2 _ hw.2 i r hr nr).trans
    (mul_le_mul_of_nonneg_left c (div_pos p a).le)
  rw [← mul_assoc,div_mul_cancel₀ _ a.ne',map_sub] at t
  have l := q i
  rw [Real.norm_eq_abs] at l
  change |logN (F (f z)) r - logN (F (f w)) r - α i (d (z-w))| ≤ _
  exact (abs_sub_le _ (α i (f z) - α i (f w)) _).trans ((add_le_add t l).trans_eq (by ring))

omit [IsUltrametricDist K] in
theorem Strict.comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → E} {y : Y} {d : Y →L[ℝ] E}
    (h : D.Strict F x α) (k : HasStrictFDerivAt f d y) (e : f y = x) :
    D.Strict (F ∘ f) y (fun i => (α i).comp d) := by
  subst x; exact h.pull k

omit [IsUltrametricDist K] in
theorem Strict.le_of_log {c : ℝ} (h : D.Strict F x α) (m : D.Full)
    (b : 0 ≤ c) (g : ∀ᶠ y in 𝓝 x, ∀ u, u ≠ 0 → logN (F y) u - logN (F x) u ≤ c * ‖y-x‖) :
    ∀ i, ‖α i‖ ≤ c := by
  intro i
  obtain ⟨a,k,l⟩ := m i
  have upper (w : E) : α i w ≤ c * ‖w‖ := by
    have t : Tendsto (fun δ : ℝ => c*‖w‖ + δ*‖w‖) (𝓝[>] 0) (𝓝 (c*‖w‖)) := by
      simpa using (show Continuous (fun δ : ℝ => c*‖w‖ + δ*‖w‖) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨U,u,p⟩ := h δ hδ
    have d : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) := by
      simpa using (show Continuous (fun r : ℝ => x + r • w) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
    have po : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,pr,s,q⟩ := (po.and (d.eventually (inter_mem u g))).exists
    have y := p.est _ s _ (mem_of_mem_nhds u) i a k l
    have z := q a l
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pr.le] at z y
    rw [map_smul,smul_eq_mul] at y
    apply (mul_le_mul_iff_right₀ pr).mp
    linarith only [z,(abs_le.mp y).1]
  apply ContinuousLinearMap.opNorm_le_bound _ b
  intro w
  have h' := upper (-w)
  rw [map_neg,norm_neg] at h'
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,upper w⟩

end Pieces

end Tilt
end SphereIntegrality
end
