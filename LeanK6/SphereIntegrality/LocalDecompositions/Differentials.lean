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
public import LeanK6.SphereIntegrality.NormDeformations.Turn
public import LeanK6.SphereIntegrality.NormDeformations.Compare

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

theorem strict_estimate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    {f' : E →L[ℝ] V} (h : HasStrictFDerivAt f f' x) (e : 0 < ε) :
    ∀ᶠ p in 𝓝 (x,x), ‖f p.1 - f p.2 - f' (p.1-p.2)‖ ≤ ε * ‖p.1-p.2‖ :=
  h.isLittleO.def e

theorem square_nhds {Y : Type} [TopologicalSpace Y] {z : Y} {P : Y × Y → Prop}
    (h : ∀ᶠ p in 𝓝 (z,z), P p) : ∃ S ∈ 𝓝 z, ∀ y ∈ S, ∀ w ∈ S, P (y,w) := by
  obtain ⟨A,a,B,b,c⟩ := mem_nhds_prod_iff.mp h
  exact ⟨_,inter_mem a b,fun _ y _ w => c ⟨y.1,w.2⟩⟩

namespace Pieces

structure Approx (D : Pieces K W ι) (F : E → Bld K W n) (α : ι → Covec E) (U : Set E)
    (ε : ℝ) : Prop where
  ortho : ∀ y ∈ U, D.Ortho (F y)
  est : ∀ y ∈ U, ∀ z ∈ U, ∀ i u, u ∈ D.space i → u ≠ 0 →
    |logN (F y) u - logN (F z) u - α i (y-z)| ≤ ε*‖y-z‖

def Strict (D : Pieces K W ι) (F : E → Bld K W n) (x : E) (α : ι → Covec E) : Prop :=
  ∀ ε > 0, ∃ U ∈ 𝓝 x, D.Approx F α U ε

omit [IsUltrametricDist K] in
theorem Strict.ortho (h : D.Strict F x α) : ∀ᶠ y in 𝓝 x, D.Ortho (F y) := by
  obtain ⟨U,u,g⟩ := h 1 one_pos
  exact mem_of_superset u (fun y => g.ortho y)

theorem Strict.near (h : D.Strict F x α) : NearNorm F (𝓝 x) (F x) := by
  obtain ⟨U,u,g⟩ := h 1 one_pos
  intro ζ p
  have b (i : ι) : ∀ᶠ y in 𝓝 x, ‖y-x‖+|α i (y-x)| < ζ := by
    have c : Continuous (fun y => ‖y-x‖+|α i (y-x)|) := by fun_prop
    exact (c.tendsto x).eventually (gt_mem_nhds (by simpa using p))
  have a := mem_of_mem_nhds u
  filter_upwards [u,eventually_all.mpr b] with y hy by'
  apply (g.ortho x a).log_abs (g.ortho y hy)
  intro i v m ne
  have e := g.est _ hy _ a i v m ne
  exact le_trans (abs_sub_abs_le_abs_sub _ _ |>.trans e |>.trans_eq (one_mul _)
    |> fun l => sub_le_iff_le_add.mp l) (by' i).le

theorem Approx.push (h : D.Approx F α U ε) (L : W ≃ₗ[K] W) :
    (D.move L).Approx (fun y => Bld.act L (F y)) α U ε := by
  refine ⟨fun y hy => (h.ortho _ hy).push _,?_⟩
  intro y hy z hz i u hu ne
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [push_log,push_log]
  exact h.est _ hy _ hz i v ((D.move_mem L _ _).mp hu)
    (by intro e; rw [e,map_zero] at ne; contradiction)

theorem Strict.push (h : D.Strict F x α) (L : W ≃ₗ[K] W) :
    (D.move L).Strict (fun y => Bld.act L (F y)) x α := by
  intro ε e
  obtain ⟨U,u,g⟩ := h ε e
  exact ⟨_,u,g.push _⟩

omit [IsUltrametricDist K] in
theorem Strict.congr {G : E → Bld K W n} (h : D.Strict F x α) (k : F =ᶠ[𝓝 x] G) :
    D.Strict G x α := by
  intro ε e
  obtain ⟨U,u,g⟩ := h ε e
  refine ⟨_,inter_mem u k,fun y hy => ?_,fun y hy z hz => ?_⟩
  · rw [← show F y = G y from hy.2]
    exact g.ortho _ hy.1
  rw [← show F y = G y from hy.2,← show F z = G z from hz.2]
  exact g.est y hy.1 z hz.1

omit [IsUltrametricDist K] in
theorem Strict.sector (h : D.Strict F x α) (e : E) (p : 0 < ε) :
    ∃ V, IsOpen V ∧ e ∈ V ∧ ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, D.Ortho (F y)) ∧ ∀ y ∈ U, ∀ z ∈ U, ∀ t : ℝ, 0 < t →
      ∀ d ∈ V, z-y = t • d → D.InBand (fun i => α i e) ε t (F y) (F z) := by
  let r := ε / (‖e‖+1)
  have rp : 0 < r := by unfold r; positivity
  have b (i : ι) : ∀ᶠ d in 𝓝 e, r*‖d‖+|α i d - α i e| < ε := by
    have c : Continuous (fun d => r*‖d‖+|α i d - α i e|) := by fun_prop
    refine (c.tendsto e).eventually (gt_mem_nhds ?_)
    rw [sub_self,abs_zero,add_zero]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) rp).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨V,a,o,m⟩ := _root_.mem_nhds_iff.mp (eventually_all.mpr b)
  obtain ⟨U,u,g⟩ := h r rp
  refine ⟨V,o,m,_,u,g.ortho,?_⟩
  intro y hy z hz t pt d hd eq i f hf ne
  have k := g.est _ hz _ hy i f hf ne
  rw [eq,norm_smul,Real.norm_of_nonneg pt.le,map_smul,smul_eq_mul] at k
  have s := abs_sub_le (logN (F z) f-logN (F y) f) (t*α i d) (t*α i e)
  rw [← mul_sub,abs_mul,abs_of_pos pt] at s
  exact s.trans ((add_le_add_left k _).trans (by linarith only [mul_lt_mul_of_pos_left (a hd i) pt]))

end Pieces

end Tilt
end SphereIntegrality
end
