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

public import LeanK6.Rigidity.HarmonicForms.OrbitGerms
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Rotations
open scoped unitInterval

variable {X W : Type} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {c : W → X} {r : ℝ} (R : Rotations ℝ c r)

include R

theorem contractible {δ : ℝ} (hδ : 0 < δ) (inc : ball (0 : W) δ ⊆ ball 0 r)
    (hc : Continuous (fun z : ball (0 : W) δ => c z.val))
    (ho : IsOpenMap (fun z : ball (0 : W) δ => c z.val)) :
    ContractibleSpace (range fun z : ball (0 : W) δ => c z.val) := by
  let U := ball (0 : W) δ
  let f : U → X := fun z => c z.val
  let q := rangeFactorization f
  let a : range f → U := Function.surjInv rangeFactorization_surjective
  have section_eq (x : range f) : q (a x) = x :=
    Function.surjInv_eq rangeFactorization_surjective x
  let L : I × U → U := fun p => ⟨(1 - p.1.val) • p.2.val,by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ p.1.property.1)) (mem_ball_zero_iff.mp p.2.property)⟩
  have hL : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _).continuousAt
  let F : I × range f → range f := fun p => q (L (p.1,a p.2))
  have open_q : IsOpenMap q := ho.subtype_mk _
  have quot : IsQuotientMap (Prod.map (id : I → I) q) :=
    (IsOpenMap.id.prodMap open_q).isQuotientMap (continuous_id.prodMap hc.rangeFactorization)
      (Function.surjective_id.prodMap rangeFactorization_surjective)
  have lift : F ∘ Prod.map (id : I → I) q = q ∘ L := by
    funext p
    have e : c p.2.val = c (a (q p.2)).val := congrArg Subtype.val (section_eq (q p.2)).symm
    obtain ⟨g,hg⟩ := R.orbit _ (inc p.2.property) _ (inc (a (q p.2)).property) e
    apply Subtype.ext
    change c ((1 - p.1.val) • (a (q p.2)).val) = c ((1 - p.1.val) • p.2.val)
    rw [hg,← (R.turn g).map_smul]
    exact R.fixed _ _ (inc (L p).property)
  have s : Continuous F := quot.continuous_iff.mpr (by rw [lift]; exact hc.rangeFactorization.comp hL)
  refine (contractible_iff_id_nullhomotopic _).mpr
    ⟨q ⟨0,mem_ball_self hδ⟩,⟨⟨⟨F,s⟩,?_,?_⟩⟩⟩
  · intro x
    change q (L (0,a x)) = x
    have e : L (0,a x) = a x := by
      apply Subtype.ext
      change ((1 : ℝ) - 0) • (a x).val = _
      rw [sub_zero,one_smul]
    rw [e,section_eq]
  · intro x
    apply congrArg q
    apply Subtype.ext
    change ((1 : ℝ) - 1) • (a x).val = 0
    rw [sub_self,zero_smul]

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

