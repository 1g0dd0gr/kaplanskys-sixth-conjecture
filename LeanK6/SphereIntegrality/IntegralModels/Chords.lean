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
public import LeanK6.SphereIntegrality.IntegralModels.Square
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

namespace Germ
variable {E : Estimate X M} {k : ℝ} {F : Germ E k} {γ : ℝ → X}
    {a b c L U : ℝ} {f g : ℝ → M}

open AffineMap
open scoped NNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Set V} {j : V → X} {P Q : ℝ → V} {C : ℝ} {D R : ℝ≥0}

structure ChartBound (F : Germ E k) (j : V → X) (B : Set V) (C : ℝ) : Prop where
  cont : ContinuousOn j B
  convex : Convex ℝ B
  pos : 0 ≤ C
  short : ∀ x ∈ B, ∀ᶠ y in 𝓝[B] x, E.bd (j x) (j y) (C*dist y x) (F.F (j x) (j y))

theorem ChartBound.along (h : F.ChartBound j B C) (m : MapsTo P (Icc 0 1) B)
    (d : LipschitzOnWith D P (Icc 0 1)) :
    ∃ f, F.Along (j ∘ P) 0 1 (2*(C*D)) f := by
  have pos := h.pos
  have e : F.Short (j ∘ P) 0 1 (C*D) := by
    intro s hs
    have t := (d.continuousOn s hs).tendsto_nhdsWithin m
    filter_upwards [t.eventually (h.short _ (m hs)),self_mem_nhdsWithin] with z hz zm
    apply E.mono hz
    rw [mul_assoc, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (d.dist_le_mul _ zm _ hs) pos
  simpa only [sub_zero,mul_one] using
    F.develop zero_le_one (mul_nonneg pos D.coe_nonneg) e (h.cont.comp d.continuousOn m)

def blend (P Q : ℝ → V) (r t : ℝ) : V := lineMap (P t) (Q t) r

theorem blend_lipschitz (hp : LipschitzOnWith D P (Icc 0 1))
    (hq : LipschitzOnWith R Q (Icc 0 1)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    LipschitzOnWith (D+R) (blend P Q r) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [blend,lineMap_apply_module,dist_eq_norm,NNReal.coe_add,add_mul]
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
  have e := hp.dist_le_mul _ hs _ ht
  have e' := hq.dist_le_mul _ hs _ ht
  rw [dist_eq_norm,dist_eq_norm] at e e'
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1)).trans e)
    ((mul_le_of_le_one_left (norm_nonneg _) hr.2).trans e')

theorem blend_cont (hp : ContinuousOn P (Icc 0 1)) (hq : ContinuousOn Q (Icc 0 1)) :
    ContinuousOn (Function.uncurry (blend P Q)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hi : MapsTo Prod.snd (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (Icc 0 1) := fun _ h => h.2
  change ContinuousOn (fun x : ℝ × ℝ => lineMap (P x.2) (Q x.2) x.1) _
  simp only [lineMap_apply_module]
  exact ((continuousOn_const.sub continuousOn_fst).smul (hp.comp continuousOn_snd hi)).add
    (continuousOn_fst.smul (hq.comp continuousOn_snd hi))

theorem ChartBound.compare (h : F.ChartBound j B C)
    (mp : MapsTo P (Icc 0 1) B) (mq : MapsTo Q (Icc 0 1) B)
    (hp : LipschitzOnWith D P (Icc 0 1)) (hq : LipschitzOnWith R Q (Icc 0 1))
    (start : P 0 = Q 0) (stop : P 1 = Q 1)
    (pf : F.Along (j ∘ P) 0 1 L f) (qg : F.Along (j ∘ Q) 0 1 U g) :
    E.gap (j (P 0)) (j (P 1)) (k+5*max (max L U) (2*(C*↑(D+R)))+5) (f 1) (g 1) := by
  let H (r : ℝ) := j ∘ blend P Q r
  have mem {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      blend P Q r t ∈ B := h.convex.lineMap_mem (mp ht) (mq ht) hr
  have cH : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) :=
    h.cont.comp (blend_cont hp.continuousOn hq.continuousOn) (fun _ hx => mem hx.1 hx.2)
  let W := max (max L U) (2*(C*↑(D+R)))
  have pos := h.pos
  have hW : 0 ≤ W := le_max_of_le_right (by positivity)
  have lW : L ≤ W := le_max_of_le_left (le_max_left _ _)
  have uW : U ≤ W := le_max_of_le_left (le_max_right _ _)
  refine homotopy (F := F) cH zero_le_one zero_le_one hW ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [H, Function.comp_apply,blend,← start,lineMap_same,const_apply]
  · intro v _
    simp only [H, Function.comp_apply,blend,← stop,lineMap_same,const_apply]
  · intro v hv
    obtain ⟨u,hu⟩ := h.along (fun _ ht => mem hv ht) (blend_lipschitz hp hq hv)
    exact ⟨u,hu.mono (le_max_right _ _)⟩
  · have e : H 0 = j ∘ P := by ext t; simp [H,blend]
    rw [e]; exact pf.mono lW
  · have e : H 1 = j ∘ Q := by ext t; simp [H,blend]
    rw [e]; exact qg.mono uW

end Germ
end SphereIntegrality
end
