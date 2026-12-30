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

public import LeanK6.Rigidity.Pentagon.Limit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

abbrev Open (m r : ℕ) [NeZero r] :=
  {q : ↥(chamber m r) // q.val ∈ Set.range Roots.toStable}

namespace Ordered

variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)

def start (m : ℕ) [Fact (2 ≤ m)] : Fin m := ⟨0,by have := (Fact.out : 2 ≤ m); omega⟩
def finish (m : ℕ) [Fact (2 ≤ m)] : Fin m := ⟨m-1,by have := (Fact.out : 2 ≤ m); omega⟩

theorem ends : start m < finish m := by
  have := hm
  change 0 < m-1
  omega

theorem first_le (i : Fin m) : start m ≤ i := Fin.mk_le_of_le_val (Nat.zero_le _)
theorem le_last (i : Fin m) : i ≤ finish m := by change i.val ≤ m - 1; omega

theorem normalized_exists (q : ↥(chamber m r)) (i : Fin m) :
    ∃ t : I, q.val.val (start m) i (finish m) = coord r t := by
  rcases (first_le i).eq_or_lt with e|a
  · subst i; exact ⟨0,left_value _ _ _⟩
  rcases (le_last i).eq_or_lt with e|b
  · subst i; exact ⟨1,right_value _ _ _ ends.ne⟩
  exact at_ratio q ⟨(_,_,_),a,b⟩

def pos (q : ↥(chamber m r)) (i : Fin m) : ℝ := (normalized_exists q i).choose.val

theorem pos_range (q : ↥(chamber m r)) (i : Fin m) : pos q i ∈ I :=
  (normalized_exists q i).choose.property

theorem at_pos (q : ↥(chamber m r)) (i : Fin m) :
    q.val.val (start m) i (finish m) = coord r (pos q i) :=
  (normalized_exists q i).choose_spec

theorem pos_start (q : ↥(chamber m r)) : pos q (start m) = 0 :=
  coord_inj (pos_range q _).1 le_rfl ((at_pos q _).symm.trans (left_value _ _ _))

theorem pos_finish (q : ↥(chamber m r)) : pos q (finish m) = 1 :=
  coord_inj (pos_range q _).1 zero_le_one ((at_pos q _).symm.trans (right_value _ _ _ ends.ne))

theorem continuous_pos (i : Fin m) : Continuous fun q : ↥(chamber m r) => pos q i := by
  have c : Continuous fun q : ↥(chamber m r) => (normalized_exists q i).choose := by
    apply (coord_embed r).continuous_iff.mpr
    change Continuous fun q : ↥(chamber m r) => coord r (pos q i)
    simp_rw [← at_pos]
    exact (continuous_apply (finish m)).comp ((continuous_apply i).comp
      ((continuous_apply (start m)).comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  exact continuous_subtypeVal.comp c

theorem pos_represented (x : Config m) (i : Fin m) :
    pos (represented r x) i =
      (x.val i - x.val (start m)) / (x.val (finish m) - x.val (start m)) := by
  have d := sub_pos.mpr (x.property ends)
  rcases (first_le i).eq_or_lt with e|a
  · subst i; rw [pos_start,sub_self,zero_div]
  rcases (le_last i).eq_or_lt with e|b
  · subst i; rw [pos_finish,div_self d.ne']
  exact coord_inj (pos_range _ _).1 (div_pos (sub_pos.mpr (x.property a)) d).le
    ((at_pos _ _).symm.trans (general_ratio x _ _ _ a b))

theorem pos_mono (q : ↥(chamber m r)) : Monotone (pos q) := by
  intro i j h
  refine isClosed_property (dense_represented m r) (p:=fun q => pos q i ≤ pos q j)
    (isClosed_le (continuous_pos _) (continuous_pos _)) ?_ q
  intro x
  rw [pos_represented,pos_represented]
  exact div_le_div_of_nonneg_right (sub_le_sub (x.property.monotone h) le_rfl)
    (sub_pos.mpr (x.property ends)).le

theorem pos_inj (q : Open m r) : Function.Injective (pos q.val) := by
  obtain ⟨x,hx⟩ := q.property
  intro i j e
  have h := (at_pos q.val i).trans ((congrArg (coord r) e).trans (at_pos q.val j).symm)
  rw [← hx] at h
  change ((x.w (start m) i / x.w (start m) (finish m) : ℂ) : OnePoint ℂ) =
    ((x.w (start m) j / x.w (start m) (finish m) : ℂ) : OnePoint ℂ) at h
  have h₀ := x.ne _ _ ends.ne
  have u := mul_right_cancel₀ h₀ ((div_eq_div_iff h₀ h₀).mp (OnePoint.coe_injective h))
  exact x.confVal_injective (congrArg (· ^ r) u)

theorem pos_strict (q : Open m r) : StrictMono (pos q.val) :=
  fun _ _ h => lt_of_le_of_ne (pos_mono q.val h.le) ((pos_inj q).ne h.ne)

end Ordered

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
