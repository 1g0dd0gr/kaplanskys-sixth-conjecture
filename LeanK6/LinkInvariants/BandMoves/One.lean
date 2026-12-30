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

public import LeanK6.LinkInvariants.BandMoves.Route

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

variable {P Q : Pattern C} {i j : End C} {u v : Loc} {r : E3}

def alongOpen (p q x : E3) := ∃ s ∈ Ioo (0:ℝ) 1, blend p q s = x

theorem alongOpen_rev (p q x : E3) : alongOpen p q x ↔ alongOpen q p x := by
  constructor <;> rintro ⟨s,t,rfl⟩ <;>
    exact ⟨1-s,⟨sub_pos.mpr t.2,sub_lt_self _ t.1⟩,blend_rev ..⟩

abbrev constOne {T : Type} (x : T) := fun _ : Unit => x

theorem reach_one (p q r : E3) (d : C) : reaches (constOne p) (constOne q) (constOne d) r =
    (fun e => d = e ∧ (r = p ∨ alongOpen p q r)) := by
  funext e
  apply propext
  constructor
  · rintro ⟨_,u,s,t,rfl⟩
    refine ⟨u,?_⟩
    rcases t.1.eq_or_lt with v|v
    · subst s;exact .inl (blend_zero ..)
    exact .inr ⟨s,⟨v,t.2⟩,rfl⟩
  rintro ⟨rfl,rfl|⟨s,t,rfl⟩⟩
  · exact ⟨(),rfl,0,left_mem_Ico.mpr zero_lt_one,blend_zero ..⟩
  exact ⟨(),rfl,s,⟨t.1.le,t.2⟩,rfl⟩

theorem Run.clear (a : Run p q) :
    Clear (constOne p) (constOne q) ∧ Clear (constOne q) (constOne p) := by
  have inj : Function.Injective (blend p q) :=
    fun s t e => level_inj a.higher (congrArg (fun v : E3 => v 2) e)
  refine ⟨fun _ _ _ _ _ _ e => ⟨Subsingleton.elim _ _,inj e⟩,?_⟩
  intro i j s t _ _ e
  exact ⟨Subsingleton.elim _ _,sub_right_inj.mp
    (inj (show blend p q (1-s) = blend p q (1-t) by rw [blend_rev,blend_rev];exact e))⟩

theorem Run.holds (a : Run p q) (i : End C) (x : E3) :
    (zone i p q x).holds
      (reaches (constOne (if i.2 then p else q)) (constOne (if i.2 then q else p)) (constOne i.1) x)
      (reaches (constOne (if i.2 then q else p)) (constOne (if i.2 then p else q)) (constOne i.1) x) := by
  have e : p ≠ q := fun h => a.higher.ne (congrArg (fun v : E3 => v 2) h)
  have k : alongOpen p q x → Inner x ∧ x 2 ∈ Ioo (p 2) (q 2) := by
    rintro ⟨s,t,rfl⟩
    exact a.inside t
  rw [reach_one,reach_one]
  by_cases f : x = p
  · subst x
    have h : ¬ alongOpen p q p := fun t => lt_irrefl _ (k t).2.1
    rcases i with ⟨d,_|_⟩ <;> simp [zone,gate,Port.holds,e,h,alongOpen_rev q p]
  by_cases g : x = q
  · subst x
    have h : ¬ alongOpen p q q := fun t => lt_irrefl _ (k t).2.2
    rcases i with ⟨d,_|_⟩ <;> simp [zone,gate,Port.holds,f,h,alongOpen_rev q p]
  by_cases b : Inner x ∧ x 2 ∈ Ioo (p 2) (q 2)
  · rcases i with ⟨d,_|_⟩ <;> simp [zone,Port.holds,f,g,b,alongOpen_rev q p]
  have h : ¬ alongOpen p q x := mt k b
  simp only [zone,ite_eq_right f,ite_eq_right g,ite_eq_right b]
  rcases i with ⟨d,_|_⟩ <;> simp [Port.holds,f,g,h,alongOpen_rev q p]

theorem run_film {I : Type} [TopologicalSpace I] (i : End C) {P Q : I → E3}
    (u : Continuous P) (v : Continuous Q) (a : ∀ t, Run (P t) (Q t)) :
    Film (fun t => zone i (P t) (Q t)) (fun t => oriented i (P t) (Q t)) := by
  refine ⟨Unit,inferInstance,fun t => constOne (if i.2 then P t else Q t),
    fun t => constOne (if i.2 then Q t else P t),constOne i.1,?_,?_,fun t => ⟨?_,?_⟩⟩
  · intro j;split_ifs <;> first | exact u | exact v
  · intro j;split_ifs <;> first | exact u | exact v
  · refine ⟨?_,?_,(a t).holds i⟩ <;> split_ifs <;>
      first | exact (a t).clear.1 | exact (a t).clear.2
  funext d x w
  simp only [oriented,drawing,constOne,exists_const]
  split_ifs <;> rfl

end LeanK6.Divisibility.Bands
end

