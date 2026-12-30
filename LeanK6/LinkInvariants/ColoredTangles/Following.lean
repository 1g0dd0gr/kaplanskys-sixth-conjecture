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

public import LeanK6.LinkInvariants.ColoredTangles.Act

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Tints
open LeanK6.Statements.Links Ends Tangle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6200
set_option synthInstance.maxSize 7000
variable {C D : Type} {π : C → D}
    {a b c d x y z u v w : Ends D} {A B E F X Y Z U V W : Ends C}

open LinkPosition
variable {I : Type} {σ : Equiv.Perm I} {ξ η ζ : I → ℝ} {col : I → D}
  {k : I → ℤ} {es : List (Event I)} {e : Event I} {m : Move I}
  {f : I → Ends D} {g h : I → Ends C} {l r t : List I}
  {α β γ : I → C}

variable {x' : ℝ}

def Follows (α β : I → C) : Move I → Prop
  | .birth _ i j => β i = β j
  | .death _ i j => α i = α j
  | .pass _ i j => α i = β j
  | .cross i j _ => α i = β i ∧ α j = β j

theorem follows_primitive {p} (u : Primitive σ η col m p)
    (h : Inner (f:=label σ η col) (s:=m.src) (t:=m.tgt)
      π (label σ η α) (label σ η β) p) : Follows α β m := by
  obtain ⟨q,w⟩ := h
  cases u with
  | cup v i j inc hc ho =>
    have l := w.retype rfl (by simp only [Move.tgt,block,label,hc,ho]) rfl rfl (cup_form hc ho) (HEq.refl q)
    obtain ⟨_,_,_,u,_⟩ := l.cup_inv
    obtain ⟨x,y⟩ := Ends.beside.inj u
    exact (Ends.strand.inj x).1.trans (Ends.strand.inj y).1.symm
  | cap v i j inc hc ho =>
    have l := w.retype (by simp only [Move.src,block,label,hc,ho]) rfl rfl rfl (cap_form hc ho) (HEq.refl q)
    obtain ⟨_,_,u,_,_⟩ := l.cap_inv
    obtain ⟨x,y⟩ := Ends.beside.inj u
    exact (Ends.strand.inj x).1.trans (Ends.strand.inj y).1.symm
  | straight v i j inc hc ho =>
    have l := w.retype rfl (by simp only [Move.tgt,block,label,hc,ho]) rfl rfl (pass_form hc ho) (HEq.refl q)
    exact (Ends.strand.inj l.wires_inv.2.1.symm).1
  | over i j =>
    obtain ⟨_,_,_,_,u,v,_⟩ := w.over_inv
    obtain ⟨x,y⟩ := Ends.beside.inj u
    obtain ⟨z,s⟩ := Ends.beside.inj v
    exact ⟨label_eq (x.trans s.symm),label_eq (y.trans z.symm)⟩
  | under i j =>
    obtain ⟨_,_,_,_,u,v,_⟩ := w.under_inv
    obtain ⟨x,y⟩ := Ends.beside.inj u
    obtain ⟨z,s⟩ := Ends.beside.inj v
    exact ⟨label_eq (x.trans s.symm),label_eq (y.trans z.symm)⟩

theorem Follows.agree (u : Follows α β m) (a : AtMove σ ξ η ζ x' m)
    (s : NoShort σ) {i : I} (h : i ∈ m.src) (k : i ∈ m.tgt) : α i = β i := by
  cases a with
  | birth => simp [Move.src] at h
  | death => simp [Move.tgt] at k
  | pass _ _ _ _ inc =>
    simp only [Move.src,Move.tgt,List.mem_singleton] at h k
    exact (inc.ne s (h.symm.trans k)).elim
  | cross =>
    simp [Move.src] at h
    rcases h with rfl|rfl
    · exact u.1
    exact u.2

theorem Follows.atVertex (u : Follows α β m) (a : AtMove σ ξ η ζ x' m)
    (r : ∀ i ∈ m.src, γ i = α i) (s : ∀ i ∈ m.tgt, γ i = β i)
    {v : I} (h : m.vertex = some v) : γ (σ.symm v) = γ v := by
  cases a with
  | birth v i j _ inc =>
    have e : γ i = γ j := (s i (by simp [Move.tgt])).trans
      (u.trans (s j (by simp [Move.tgt])).symm)
    simp only [Move.vertex,Option.some.injEq] at h
    subst h
    rcases inc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  | death v i j _ inc =>
    have e : γ i = γ j := (r i (by simp [Move.src])).trans
      (u.trans (r j (by simp [Move.src])).symm)
    simp only [Move.vertex,Option.some.injEq] at h
    subst h
    rcases inc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  | pass v i j _ inc =>
    have e : γ i = γ j := (r i (by simp [Move.src])).trans
      (u.trans (s j (by simp [Move.tgt])).symm)
    simp only [Move.vertex,Option.some.injEq] at h
    subst h
    rcases inc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  | cross => simp [Move.vertex] at h

end LeanK6.Divisibility.Tints
end

