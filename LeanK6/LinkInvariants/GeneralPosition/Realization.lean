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
public import LeanK6.LinkInvariants.GeneralPosition.Tangle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open LeanK6.Statements.Links

variable {C : Type}

inductive Realizes (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C) :
    List (Event V) → (s t : List V) →
      Tangle C (row (label σ y color) s) (row (label σ y color) t) → Prop where
  | wires (s : List V) : Realizes σ x y z color [] s s (.wires (row (label σ y color) s))
  | step (e : Event V) {es : List (Event V)} {t : List V} {p q}
      (valid : Valid σ x y z e)
      (action : Primitive σ y color e.move p)
      (rest : Realizes σ x y z color es e.tgt t q) :
      Realizes σ x y z color (e :: es) e.src t ((surround (label σ y color) e p).stack q)

def Draws (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C)
    (D : Tangle C .empty .empty) : Prop :=
  ∃ es, Trace σ x y z es ∧ Realizes σ x y z color es [] [] D

variable {σ : Equiv.Perm V} {x y z : V → ℝ} {color : V → C}
  {s t : List V} {es fs : List (Event V)} {D D' : Tangle C .empty .empty}

theorem Realizes.runs {p} (a : Realizes σ x y z color es s t p) : Runs s es t := by
  induction a with
  | wires => rfl
  | step _ _ _ _ ih => exact ⟨rfl,ih⟩

theorem Realizes.determined {p q} (a : Realizes σ x y z color es s t p)
    (b : Realizes σ x y z color es s t q) : p = q := by
  induction a with
  | wires => cases b; rfl
  | step e _ act _ ih =>
    cases b with
    | step _ _ act' rest' => rw [act.unique act',ih rest']

theorem Runs.realizes (a : Runs s es t)
    (sound : ∀ e ∈ es, Valid σ x y z e) (hc : ∀ i, color (σ i) = color i) :
    ∃ p, Realizes σ x y z color es s t p := by
  induction es generalizing s with
  | nil =>
    change s = t at a
    subst t
    exact ⟨_,.wires s⟩
  | cons e es ih =>
    obtain ⟨rfl,next⟩ := a
    have valid := sound e (List.mem_cons_self ..)
    obtain ⟨p,act⟩ := valid.action.primitive hc
    obtain ⟨q,tail⟩ := ih next (fun a ha => sound a (List.mem_cons_of_mem _ ha))
    exact ⟨_,.step e valid act tail⟩

theorem Trace.realizes (T : Trace σ x y z es) (hc : ∀ i, color (σ i) = color i) :
    ∃! D : Tangle C .empty .empty, Realizes σ x y z color es [] [] D := by
  obtain ⟨d,hd⟩ := T.path.realizes T.sound hc
  exact ⟨d,hd,fun _ h => h.determined hd⟩

theorem Draws.determined [Finite V] (a : Draws σ x y z color D) (b : Draws σ x y z color D')
    (r : Regular x y) (s : NoShort σ) : D = D' := by
  obtain ⟨es,T,ha⟩ := a
  obtain ⟨fs,U,hb⟩ := b
  obtain rfl := T.determined U r s
  exact ha.determined hb

theorem scan_tangle [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) :
    ∃! D : Tangle C .empty .empty, Draws σ x y z color D := by
  obtain ⟨es,T⟩ := scan r s z
  obtain ⟨D,hD,_⟩ := T.realizes hc
  have d : Draws σ x y z color D := ⟨es,T,hD⟩
  exact ⟨D,d,fun _ h => h.determined d r s⟩

def Components (σ : Equiv.Perm V) := Quot (fun i j => σ i = j)

def component (σ : Equiv.Perm V) (i : V) : Components σ := Quot.mk _ i

@[simp] theorem component_next (σ : Equiv.Perm V) (i : V) :
    component σ (σ i) = component σ i :=
  (Quot.sound (r := fun i j => σ i = j) (a := i) (b := σ i) rfl).symm

theorem scan_components [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (c : Components σ → C) :
    ∃! D : Tangle C .empty .empty, Draws σ x y z (c ∘ component σ) D :=
  scan_tangle r s z (fun i => congrArg c (component_next σ i))

def diagram [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) : Tangle C .empty .empty :=
  (scan_tangle r s z hc).exists.choose

theorem diagram_draws [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) :
    Draws σ x y z color (diagram r s z hc) :=
  (scan_tangle r s z hc).exists.choose_spec

def framedDiagram [Finite V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) : FramedLink C :=
  Quot.mk _ (diagram r s z hc)

theorem Draws.framed_eq [Finite V] (a : Draws σ x y z color D)
    (r : Regular x y) (s : NoShort σ) (hc : ∀ i, color (σ i) = color i) :
    Quot.mk Isotopic D = framedDiagram r s z hc :=
  congrArg (Quot.mk Isotopic) (a.determined (diagram_draws r s z hc) r s)

theorem Draws.on_trace [Finite V] (a : Draws σ x y z color D)
    (r : Regular x y) (s : NoShort σ) (T : Trace σ x y z es) :
    Realizes σ x y z color es [] [] D := by
  obtain ⟨fs,U,h⟩ := a
  exact U.determined T r s ▸ h

theorem diagram_realizes [Finite V] (r : Regular x y) (s : NoShort σ)
    (hc : ∀ i, color (σ i) = color i) (T : Trace σ x y z es) :
    Realizes σ x y z color es [] [] (diagram r s z hc) :=
  (diagram_draws r s z hc).on_trace r s T

theorem diagram_spatial [Finite V] (r : Regular x y) (s : NoShort σ)
    (A : InteriorsDisjoint σ x y z) (hc : ∀ i, color (σ i) = color i) :
    ∃! es, Trace σ x y z es ∧ (∀ e ∈ es, StrictDepth σ y z e) ∧
      Realizes σ x y z color es [] [] (diagram r s z hc) := by
  obtain ⟨es,T,strict⟩ := scan_spatial r s A
  exact ⟨es,⟨T,strict,diagram_realizes r s hc T⟩,fun _ H => H.1.determined T r s⟩

def componentColor (hc : ∀ i, color (σ i) = color i) : Components σ → C :=
  Quot.lift color (fun i _ e => (hc i).symm.trans (congrArg color e))

@[simp] theorem componentColor_apply (hc : ∀ i, color (σ i) = color i) (i : V) :
    componentColor hc (component σ i) = color i := rfl

theorem componentColor_unique (hc : ∀ i, color (σ i) = color i)
    (c : Components σ → C) (h : ∀ i, c (component σ i) = color i) : c = componentColor hc := by
  funext i
  exact Quot.inductionOn i h

theorem empty_draws [IsEmpty V] (σ : Equiv.Perm V) (x y z : V → ℝ) (color : V → C) :
    Draws σ x y z color (.wires .empty) := by
  refine ⟨[],⟨.nil,?_,by simp,rfl⟩,.wires []⟩
  intro t
  constructor
  · rintro (⟨v,_⟩|⟨v,_⟩) <;> exact isEmptyElim v
  · simp

theorem framedDiagram_empty [IsEmpty V] (r : Regular x y) (s : NoShort σ) (z : V → ℝ)
    (hc : ∀ i, color (σ i) = color i) :
    framedDiagram r s z hc = FramedLink.none C :=
  ((empty_draws σ x y z color).framed_eq r s hc).symm

end LeanK6.Divisibility.LinkPosition
end

