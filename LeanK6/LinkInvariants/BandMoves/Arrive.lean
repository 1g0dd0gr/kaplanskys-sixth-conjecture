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

public import LeanK6.LinkInvariants.BandMoves.Travel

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

variable {n : ℕ} {d₀ : Fin n → End C} {X Y : Fin n → Loc} {ε : Bool} {i j : Fin n}
    {e : C}

def seen (ε : Bool) (h k : ℝ) (d : Fin n → End C) (X Y : Fin n → Loc) (p : E3) (e : C) :=
  reaches (node ε h k d X Y) (node (!ε) h k d X Y) (fun i => (d i).1) p e

theorem seen_bottom (a : h < k) (b : p 1 = h) :
    seen ε h k d₀ X Y p = (fun e => (e,ε) ∈ inbox (spot p) (rowOf d₀ X)) := by
  funext e
  apply propext
  simp only [seen,reaches,mem_inbox,rowOf,List.mem_ofFn,Prod.mk.injEq]
  constructor
  · rintro ⟨i,rfl,s,g,rfl⟩
    rw [along,lift_one] at b
    obtain ⟨rfl,u⟩ := progress_zero g (level_inj a (b.trans (blend_zero ..).symm))
    exact ⟨i,Prod.ext rfl u,by simp [node,u]⟩
  rintro ⟨i,d,v⟩
  have t := congrArg Prod.snd d
  change (d₀ i).2 = ε at t
  exact ⟨i,congrArg Prod.fst d,0,left_mem_Ico.mpr zero_lt_one,by
    rw [blend_zero,node,ite_eq_left t,v,← b,lift_spot]⟩

theorem seen_top (a : h < k) (b : p 1 = k) :
    seen ε h k d₀ X Y p = (fun e => (e,!ε) ∈ inbox (spot p) (rowOf d₀ Y)) := by
  funext e
  apply propext
  simp only [seen,reaches,mem_inbox,rowOf,List.mem_ofFn,Prod.mk.injEq]
  constructor
  · rintro ⟨i,rfl,s,g,rfl⟩
    rw [along,lift_one] at b
    obtain ⟨rfl,u⟩ := progress_one g (level_inj a (b.trans (blend_one ..).symm))
    exact ⟨i,Prod.ext rfl u,by simp [node,u]⟩
  rintro ⟨i,d,v⟩
  have t := congrArg Prod.snd d
  change (d₀ i).2 = !ε at t
  exact ⟨i,congrArg Prod.fst d,0,left_mem_Ico.mpr zero_lt_one,by
    rw [blend_zero,node,ite_eq_right (by simp [t]),v,← b,lift_spot]⟩

theorem seen_middle (b : p 1 ≠ h) (c : p 1 ≠ k) (a : seen ε h k d₀ X Y p e) :
    seen (!ε) h k d₀ X Y p e := by
  obtain ⟨i,d,t,w,u⟩ := a
  have z : 0 < t := w.1.lt_of_ne fun v => by
    subst t
    rw [blend_zero,node] at u
    split at u
    · exact b (congrArg (fun z : E3 => z 1) u.symm)
    exact c (congrArg (fun z : E3 => z 1) u.symm)
  refine ⟨i,d,1-t,⟨(sub_pos.mpr w.2).le,sub_lt_self _ z⟩,?_⟩
  rw [Bool.not_not,blend_rev,u]

theorem Safe.seen_inside (g : Safe L R (rowOf d₀ X) (rowOf d₀ Y)) (a : h < k)
    (u : seen ε h k d₀ X Y p e) : p 0 ∈ Ioo L R ∧ p 1 ∈ Icc h k := by
  obtain ⟨i,_,s,w,rfl⟩ := u
  rw [along,lift_zero,lift_one]
  have b := progress_mem ε (d₀ i) w
  refine ⟨blend_in (g.low.of_row i) (g.high.of_row i) b,?_,?_⟩
  · simpa using blend_le (le_refl h) a.le b
  simpa using blend_le a.le (le_refl k) b

end LeanK6.Divisibility.Bands
end

