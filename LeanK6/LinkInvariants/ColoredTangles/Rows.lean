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

public import LeanK6.LinkInvariants.ColoredTangles.Patch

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

theorem twist_tint {p q log rec'} (u : Twisted σ ξ η ζ col k es l t p log)
    (v : Twisted σ ξ η ζ α k es l t q rec') (j : ∀ i, π (α i) = col i) : Tint π p q := by
  induction u generalizing rec' with
  | wires =>
    cases v
    exact .wires (Labels.onRow (fun i _ => .one _ _ _ (j i)))
  | step e h a _ ih =>
    cases v with | step _ _ act tail =>
    exact .stack (event_tint j a act k) (ih tail)

def Aligned (σ : Equiv.Perm I) (ξ η ζ : I → ℝ) (π : C → D) (col : I → D)
    (k : I → ℤ) (es : List (Event I)) (l t : List I) {A : Ends C}
    (q : Tangle C A .empty) (γ : I → C) : Prop :=
  A = row (label σ η γ) l ∧ (∀ e ∈ es, Fits σ π col γ e) ∧
    ∀ {p log}, Twisted σ ξ η ζ γ k es l t p log → (∀ i, π (γ i) = col i) → HEq q p

theorem same_event {p w} {q : Tangle C A B}
    (u : Primitive σ η col e.move p) (v : Primitive σ η γ e.move w)
    (h : Tint π (surround (label σ η col) e (adjusted (label σ η col) k e.move p)) q)
    (i : ∀ j, π (γ j) = col j)
    (x : A = row (label σ η γ) e.src) (y : B = row (label σ η γ) e.tgt) :
    HEq q (surround (label σ η γ) e (adjusted (label σ η γ) k e.move w)) := by
  subst A B
  exact heq_of_eq (event_fixed π u k h (event_tint i u v k))

theorem heq_stack {p : Tangle C A B} {q : Tangle C B E}
    {v : Tangle C X Y} {w : Tangle C Y Z}
    (a : A = X) (b : B = Y) (c : E = Z) (u : HEq p v) (t : HEq q w) :
    HEq (p ≫ q) (v ≫ w) := by
  subst X Y Z
  cases u
  cases t
  rfl

theorem align [Finite I] [Nonempty C] {p log} {q : Tangle C A .empty}
    (r : Regular ξ η) (s : NoShort σ) (u : Twisted σ ξ η ζ col k es l t p log)
    (v : Tint π p q) (end' : t = [])
    (good : ∀ e ∈ es, Valid σ ξ η ζ e)
    (incr : es.Pairwise (fun e f => e.height < f.height)) :
    ∃ β, ∀ γ, SameOn es γ β → Aligned σ ξ η ζ π col k es l t q γ := by
  induction u generalizing A with
  | wires l =>
    subst l
    obtain ⟨_,e,d⟩ := v.wires_inv
    subst A
    cases d
    refine ⟨Classical.arbitrary _,fun γ _ => ⟨rfl,fun _ h => (List.not_mem_nil h).elim,?_⟩⟩
    intro p log w _
    cases w
    rfl
  | @step e tail t p q' log h a _ ih =>
    obtain ⟨b₀,f,g,j,w,rfl⟩ := v.stack_inv
    have later (d) (hd : d ∈ tail) := good d (.tail _ hd)
    obtain ⟨lt,order⟩ := List.pairwise_cons.mp incr
    obtain ⟨β,b⟩ := ih w end' later order
    obtain ⟨α,z⟩ := row_find j.ends.1 (before_nodup h r s)
    have l := (b β (fun _ _ _ _ => rfl)).1
    obtain ⟨out,fit⟩ := fit_event h s a j z l
    refine ⟨patch e α β,?_⟩
    intro γ n
    have run := b γ (patch_later h r s later lt out n)
    have inp : A = row (label σ η γ) e.src := by
      apply z.trans
      apply row_congr
      intro i hi
      unfold label
      rw [n e (.head _) i (.inl hi),patch,ite_eq_left hi]
    refine ⟨inp,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact fit γ (n _ (.head _))
      exact run.2.1 _ hd
    intro p' log' next er
    cases next with
    | step _ _ act rest =>
      exact heq_stack inp run.1 (by rw [end']; rfl)
        (same_event a act j er inp run.1) (run.2.2 rest er)

end LeanK6.Divisibility.Tints
end

