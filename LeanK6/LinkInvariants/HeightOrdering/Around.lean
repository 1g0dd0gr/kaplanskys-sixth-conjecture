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
public import LeanK6.LinkInvariants.HeightOrdering.Context

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Layering

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

variable {C : Type}

open LinkPosition (Move Event row block surround)

variable {V : Type*}

namespace Diagram

theorem eval_mpr {A B D E : Port C} (p : Diagram D E) (P : Mask)
    (ha : A = D) (hb : B = E) :
    Matches (eval ((congrArg₂ Diagram ha hb).mpr p) P) (p.eval P) := by
  subst D E
  rfl

variable (F : V → Ends C) (depth : V → ℤ)

def peel (r : List V) : ∀ s, Diagram (rowPort F depth (s ++ r))
    (.join (blockPort F depth s) (rowPort F depth r))
  | [] => .leftInv _
  | [_] => .wires _
  | i :: j :: s => .stack (.pair (.wires (atom F depth i)) (peel r (j :: s))) (.assocInv _ _ _)

def pack (r : List V) : ∀ t, Diagram (.join (blockPort F depth t) (rowPort F depth r))
    (rowPort F depth (t ++ r))
  | [] => .left _
  | [_] => .wires _
  | i :: j :: t => .stack (.assoc _ _ _) (.pair (.wires (atom F depth i)) (pack r (j :: t)))

def extend {s t : List V} (p : Diagram (rowPort F depth s) (rowPort F depth t)) :
    ∀ l, Diagram (rowPort F depth (l ++ s)) (rowPort F depth (l ++ t))
  | [] => p
  | i :: l => .pair (.wires (atom F depth i)) (extend p l)

def around (e : Event V)
    (p : Diagram (blockPort F depth e.move.src) (blockPort F depth e.move.tgt)) :
    Diagram (rowPort F depth e.src) (rowPort F depth e.tgt) := by
  unfold Event.src Event.tgt
  rw [List.append_assoc, List.append_assoc]
  exact extend F depth
    ((peel F depth e.right e.move.src).stack
      ((p.pair (.wires (rowPort F depth e.right))).stack (pack F depth e.right e.move.tgt)))
    e.left

variable (P : Mask)

theorem eval_peel (s r : List V) : Matches ((peel F depth r s).eval P)
    (𝟙 ((blockPort F depth s).view P * (rowPort F depth r).view P)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases s with
    | nil => rfl
    | cons j s =>
      rw [peel, eval_stack, eval_pair]
      exact ((Matches.refl (𝟙 ((atom F depth i).view P))).both_id ih).comp_id (Matches.refl _)

theorem eval_pack (s r : List V) : Matches ((pack F depth r s).eval P)
    (𝟙 ((blockPort F depth s).view P * (rowPort F depth r).view P)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    cases s with
    | nil => rfl
    | cons j s =>
      rw [pack, eval_stack, eval_pair]
      exact (Matches.refl _).id_comp ((Matches.refl (𝟙 ((atom F depth i).view P))).both_id ih)

theorem eval_extend {s t : List V} (p : Diagram (rowPort F depth s) (rowPort F depth t))
    (l : List V) : Matches ((extend F depth p l).eval P)
    (𝟙 ((rowPort F depth l).view P) ⊚ p.eval P) := by
  induction l with
  | nil => exact .of_eq (nil_both _).symm
  | cons i l ih =>
    rw [extend, eval_pair]
    refine ((Matches.refl (𝟙 ((atom F depth i).view P))).pair ih).trans (.of_eq ?_)
    rw [← both_assoc, both_id]
    rfl

theorem eval_around (e : Event V)
    (p : Diagram (blockPort F depth e.move.src) (blockPort F depth e.move.tgt)) :
    Matches ((around F depth e p).eval P)
      (context ((rowPort F depth e.left).view P) (p.eval P) ((rowPort F depth e.right).view P)) := by
  unfold around
  refine (eval_mpr _ P (congrArg (rowPort F depth) (List.append_assoc _ _ _)) rfl).trans ?_
  refine (eval_mpr _ P rfl (congrArg (rowPort F depth) (List.append_assoc _ _ _))).trans ?_
  refine (eval_extend F depth P _ _).trans ((Matches.refl _).pair ?_)
  rw [eval_stack, eval_stack, eval_pair]
  exact (eval_peel F depth P _ _).id_comp
    ((Matches.refl _).comp_id (eval_pack F depth P _ _))

theorem full_around (e : Event V)
    {p : Diagram (blockPort F depth e.move.src) (blockPort F depth e.move.tgt)}
    {q : Tangle C (block F e.move.src) (block F e.move.tgt)}
    (h : Matches p.full (translate q)) :
    Matches (around F depth e p).full (translate (surround F e q)) :=
  (eval_around F depth allDepths e p).trans
    ((h.context (rowPort_full F depth e.left) (rowPort_full F depth e.right)).trans
      (translate_surround F e q).symm)

theorem eval_cut (e : Event V)
    {p : Diagram (blockPort F depth e.move.src) (blockPort F depth e.move.tgt)}
    {q : Tangle C (block F e.move.src) (block F e.move.tgt)}
    (h : Matches (p.eval P) (translate q)) :
    Matches ((around F depth e p).eval P) (translate (surround F (cut depth P e) q)) :=
  (eval_around F depth P e p).trans
    ((h.context (rowPort_view F depth P e.left) (rowPort_view F depth P e.right)).trans
      (translate_surround F (cut depth P e) q).symm)

theorem eval_erased (e : Event V)
    {p : Diagram (blockPort F depth e.move.src) (blockPort F depth e.move.tgt)}
    {x : Row C} (h : Matches (p.eval P) (𝟙 x)) :
    Matches ((around F depth e p).eval P) (𝟙 (flatten (row F (restrict depth P e.src)))) := by
  have k := (eval_around F depth P e p).trans
    ((h.context rfl rfl).trans (.of_eq (context_id _ _ _)))
  exact k.id_target.trans (.id (rowPort_view F depth P e.src))

end Diagram

end LeanK6.Divisibility.Layering
end

