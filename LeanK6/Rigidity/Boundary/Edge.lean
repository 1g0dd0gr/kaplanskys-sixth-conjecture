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

public import LeanK6.Rigidity.Boundary.Arc
public import LeanK6.Rigidity.Boundary.FractionalLinear
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter
open PowerSumCurve
open scoped unitInterval

variable {m r : ℕ} [NeZero r]

theorem left_value (y : Stable m r) (i k : Fin m) :
    y.val i i k = coord r 0 := by
  rw [coord,root_zero]
  refine isClosed_property dense_open (p := fun z : Stable m r => z.val i i k = ↑(0 : ℂ))
    (isClosed_eq ?_ continuous_const) ?_ y
  · exact (continuous_apply k).comp ((continuous_apply i).comp
      ((continuous_apply i).comp continuous_subtypeVal))
  · intro x
    change ((x.w i i / x.w i k : ℂ) : OnePoint ℂ) = _
    rw [x.diag,zero_div]

omit [NeZero r] in
theorem right_value (y : Stable m r) (i k : Fin m) (h : i ≠ k) :
    y.val i k k = coord r 1 := by
  rw [coord,root_one]
  refine isClosed_property dense_open (p := fun z : Stable m r => z.val i k k = ↑(1 : ℂ))
    (isClosed_eq ?_ continuous_const) ?_ y
  · exact (continuous_apply k).comp ((continuous_apply k).comp
      ((continuous_apply i).comp continuous_subtypeVal))
  · intro x
    change ((x.w i k / x.w i k : ℂ) : OnePoint ℂ) = _
    rw [div_self (x.ne i k h)]

/-- The normalized ratio of the four-point interval, including both
endpoint grafts. The outside marking is the last of the four. -/
theorem edge_value (t : I) : (edge r t).val 0 1 2 = coord r (1-t) := by
  by_cases h₀ : t = 0
  · rw [h₀,Set.Icc.coe_zero,sub_zero,edge_zero]
    simp only [Join.graft_val,Join.ratio,mem_run]
    norm_num
    change (pair r).val 0 1 1 = _
    exact right_value _ _ _ (by decide)
  by_cases h₁ : t = 1
  · rw [h₁,Set.Icc.coe_one,sub_self,edge_one]
    simp only [Join.graft_val,Join.ratio,mem_run]
    norm_num
    change (pair r).val 0 0 1 = _
    exact left_value _ _ _
  have a : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun e => h₀ (Subtype.ext e.symm)
  have b : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun e => h₁ (Subtype.ext e)
  have h := FractionalLinear.four a b
  rw [edge,dite_eq_left h]
  change (realRoots r (three (1-t) h)).ratio 0 1 2 = _
  rw [arc_real,arc_value]
  change coord r ((1-(t:ℝ)-0)/(1-0 : ℝ)) = _
  rw [sub_zero,sub_zero,div_one]

theorem edge_arc (t : I) : (edge r t).val = arc r (1-t) := by
  obtain ⟨s,hs⟩ := restrict_arc (id : Fin 3 → Fin 3) strictMono_id (edge_chamber (r:=r) t)
  change (edge r t).val = arc r s at hs
  have e := edge_value (r:=r) t
  rw [hs,arc_value] at e
  rw [hs,coord_inj s.property.1 (sub_nonneg.mpr t.property.2) e]

theorem edge_continuous : Continuous (edge r) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have eq : (Subtype.val ∘ edge r) = (fun t : I => arc r t.val) ∘ unitInterval.symm :=
    funext fun t => edge_arc t
  rw [eq]
  exact arc_continuous.comp unitInterval.continuous_symm

/-- Continuity also holds on the cover, where the labels of the roots
are retained. -/
theorem chamber_continuous : Continuous fun t : I => lifted (edge r t) :=
  lifted_continuousOn.comp_continuous edge_continuous edge_chamber

abbrev Quad := OnePoint ℂ × OnePoint ℂ × OnePoint ℂ × OnePoint ℂ

def four (y : Ratios 4) : Quad :=
  (y 0 1 2,y 0 1 3,y 0 2 3,y 1 2 3)

theorem four_continuous : Continuous four := by
  have c (i j k : Fin 4) : Continuous (fun y : Ratios 4 => y i j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))
  exact (c 0 1 2).prodMk ((c 0 1 3).prodMk ((c 0 2 3).prodMk (c 1 2 3)))

/-- All ratios are determined by the four increasing triples in the
closed positive chamber. This also handles repeated indices. -/
theorem four_inj {y z : Stable 4 r} (hy : y ∈ chamber 4 r) (hz : z ∈ chamber 4 r)
    (h : four y.val = four z.val) : y = z := by
  have rest (l : Fin 4) : restrict l.succAbove y.val = restrict l.succAbove z.val := by
    apply restrict_eq l.succAbove l.strictMono_succAbove hy hz
    fin_cases l
    · exact congrArg (fun x : Quad => x.2.2.2) h
    · exact congrArg (fun x : Quad => x.2.2.1) h
    · exact congrArg (fun x : Quad => x.2.1) h
    · exact congrArg (fun x : Quad => x.1) h
  apply Subtype.ext
  funext i j k
  let g : Fin 3 → Fin 4 := ![i,j,k]
  have hn : ¬ Function.Surjective g := by
    intro h
    have e := Fintype.card_le_of_surjective g h
    norm_num at e
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨l,hl⟩ := hn
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (show i ≠ l from hl 0)
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (show j ≠ l from hl 1)
  obtain ⟨c,hc⟩ := Fin.exists_succAbove_eq (show k ≠ l from hl 2)
  rw [← ha,← hb,← hc]
  exact congrFun (congrFun (congrFun (rest l) a) b) c

abbrev Closed (r : ℕ) [NeZero r] := ↥(chamber 4 r)

def sorted (r : ℕ) [NeZero r] (y : Closed r) := four y.val.val

theorem sorted_embedding : IsClosedEmbedding (sorted r) := by
  have : CompactSpace (Closed r) := isCompact_iff_compactSpace.mp chamber_closed.isCompact
  apply Continuous.isClosedEmbedding (four_continuous.comp
    (continuous_subtypeVal.comp continuous_subtypeVal))
  intro x y h
  exact Subtype.ext (four_inj x.property y.property h)

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
