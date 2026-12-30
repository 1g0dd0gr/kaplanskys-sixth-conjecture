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

public import LeanK6.LinkInvariants.HeightIntervals.Isolate
public import LeanK6.LinkInvariants.HeightIntervals.Portion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Layering

structure Centered (σ : Equiv.Perm V) (x y z : V → ℝ) : Prop where
  height : Heights σ y
  space : Separated σ x y z
  short : NoShort σ

structure Strip (σ : Equiv.Perm V) (x y z : V → ℝ) (h : ℝ)
    (X Y Z : V → ℝ) (lo hi : ℝ) (es : List (Event V)) : Prop where
  center : Centered σ x y z
  regular : Regular X Y
  trace : Trace σ X Y Z es
  slab : ∀ t, t ∈ Icc lo hi → Controls σ x y z h X Y Z t

namespace Strip

variable [Finite V] {es : List (Event V)} {e : Event V} {d : ℤ}
    (S : Strip σ x y z h X Y Z a b es)
local notation "D" => depth σ x y z h

include S

omit [Finite V] in
theorem local_control (he : e ∈ portion a b es) : Controls σ x y z h X Y Z e.height := by
  obtain ⟨_,u,v⟩ := mem_portion.mp he
  exact S.slab _ ⟨u.le,v.le⟩

omit [Finite V] in
theorem sound (he : e ∈ portion a b es) : Valid σ X Y Z e :=
  S.trace.sound _ (mem_portion.mp he).1

theorem respects : ∀ e ∈ portion a b es, Respects D e.move :=
  fun _ he => (S.local_control he).respects S.center.height S.center.space S.regular
    S.center.short (S.sound he).action

theorem isolated : ∀ e ∈ portion a b es, Isolated D e :=
  fun _ he => Controls.isolated S.center.height S.center.space S.regular S.center.short
    (S.local_control he) (S.sound he)

def picked (d : ℤ) (es : List (Event V)) (dep : V → ℤ) :=
  es.filter fun e => selected dep (only d) e.move

theorem choice_iff : e ∈ picked d (portion a b es) D ↔
    e ∈ portion a b es ∧ ∃ v, e.move.vertex = some v ∧ y v = h ∧ D v = d := by
  unfold picked
  rw [List.mem_filter]
  apply and_congr_right
  intro m
  exact (S.local_control m).selection S.center.height S.center.space S.regular S.center.short
    (S.sound m).action d

theorem has_choice : (∃ e, e ∈ picked d (portion a b es) D) ↔
    ∃ v, y v = h ∧ D v = d ∧ Y v ∈ Ioo a b := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨m,v,ev,yv,dv⟩ := S.choice_iff.mp he
    have hv := (at_vertex (S.sound m).action ev).1
    exact ⟨v,yv,dv,hv.symm ▸ (mem_portion.mp m).2⟩
  · rintro ⟨v,yv,dv,hv⟩
    obtain ⟨e,⟨m,et,ev⟩,_⟩ := S.trace.vertex S.regular S.center.short v
    exact ⟨e,S.choice_iff.mpr ⟨mem_portion.mpr ⟨m,et.symm ▸ hv⟩,v,ev,yv,dv⟩⟩

theorem singleton (he : e ∈ picked d (portion a b es) D) :
    picked d (portion a b es) D = [e] := by
  have nd : (picked d (portion a b es) D).Nodup := (S.trace.nodup.filter _).filter _
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_singleton _)).mpr
  intro f
  rw [List.mem_singleton]
  refine ⟨fun hf => ?_,by rintro rfl; exact he⟩
  obtain ⟨m,v,ev,yv,dv⟩ := S.choice_iff.mp he
  obtain ⟨n,w,fw,yw,dw⟩ := S.choice_iff.mp hf
  have vw := vertex_unique S.center.height S.center.space yv yw (dv.trans dw.symm)
  subst w
  exact S.trace.eq_of_height_eq (mem_portion.mp n).1 (mem_portion.mp m).1
    ((at_vertex (S.sound n).action fw).1.symm.trans (at_vertex (S.sound m).action ev).1)

theorem script_single (he : e ∈ picked d (portion a b es) D) :
    script (restrictEvents D (only d) (portion a b es)) = [bare e.move] := by
  change script ((picked _ _ _).map (cut D (only d))) = _
  rw [S.singleton he]
  exact congrArg (fun a => [a]) ((S.isolated _ (S.choice_iff.mp he).1).cut d (List.mem_filter.mp he).2)

end Strip

end LeanK6.Divisibility.Slabs
end

