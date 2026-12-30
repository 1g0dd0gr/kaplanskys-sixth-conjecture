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

public import LeanK6.LinkInvariants.RibbonTangles.Components

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Reading each port of a placement in its original position (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


open LeanK6.IntegralTensors.Permutation

variable {I L J : Type*} {E : Type} {K : Type*}
    {r n : ℕ} {d : L → ℕ} {C : I → L} {s t : J → List I}
    {j : Fin r → J} {F : Frame n}

def promote (d : L → ℕ) (C : I → L) : (l : List I) →
    WordIndex (fun i => d (C i)) l → WordIndex d (l.map C)
  | [], _ => fun i => Fin.elim0 i
  | a :: l, x => splitHead d (C a) (l.map C)
      (x (0 : Fin (l.length + 1)),promote d C l (fun i => x i.succ))

theorem digits_promote (l : List I) (x : WordIndex (fun i => d (C i)) l) :
    digits (promote d C l x) = digits x := by
  induction l with
  | nil => simp [digits]
  | cons a l ih =>
    rw [digits,digits,List.ofFn_succ,List.ofFn_succ]
    simp only [promote,splitHead]
    exact congrArg (List.cons _) (ih (fun i => x i.succ))

/-- The scalar chart of a diagram indexed by a list of colors. -/
theorem Shows.number {D : Diag K d} {c : E → L} {u v : List E} {s t : List L}
    {B : Array K d s t} (hb : D s t B) (hu : s = u.map c) (hv : t = v.map c) :
    ∃ A, Shows D c u v A ∧
      ∀ (x y : Choice d c) (i : WordIndex d s) (j : WordIndex d t),
        digits i = u.map (fun e => (x e).val) →
        digits j = v.map (fun e => (y e).val) → A x y = B j i := by
  subst s t
  refine ⟨fun x y => B (pick d c v y) (pick d c u x),
    Shows.of_read B hb (fun _ _ => rfl),fun x y i j hu hv => ?_⟩
  rw [← digits_pick u x] at hu
  rw [← digits_pick v y] at hv
  rw [digits_injective hu,digits_injective hv]

namespace Numbering

/-- The wires at a fixed vertex listed in the given tensor order. -/
def wires (π : E ≃ Port s j) (w : Fin r) : List E :=
  List.ofFn (fun k : Fin (s (j w)).length => π.symm ⟨w,k⟩)

theorem wires_ends (π : E ≃ Port s j) (w : Fin r) :
    Ends (fun e => (π e).1) {w} [] (wires π w) := by
  constructor
  · apply List.nodup_ofFn.mpr
    intro a b h
    exact eq_of_heq (Sigma.mk.inj (π.symm.injective h)).2
  · intro e
    rw [wires,List.mem_ofFn]
    simp only [Finset.mem_singleton,List.not_mem_nil,not_false_eq_true,and_true]
    constructor
    · rintro ⟨k,rfl⟩
      rw [Equiv.apply_symm_apply]
    · intro h
      obtain ⟨⟨z,k⟩,rfl⟩ := π.symm.surjective e
      rw [Equiv.apply_symm_apply] at h
      change z = w at h
      subst z
      exact ⟨k,rfl⟩

theorem wires_labels (π : E ≃ Port s j) (w : Fin r)
    {c : E → L} (hc : ∀ e, C (label s j (π e)) = c e) :
    (s (j w)).map C = (wires π w).map c := by
  rw [wires,List.map_ofFn]
  have he : c ∘ (fun k : Fin (s (j w)).length => π.symm ⟨w,k⟩) =
      C ∘ (s (j w)).get := by
    funext k
    simp only [Function.comp_apply,← hc,Equiv.apply_symm_apply]
    rfl
  rw [he,← List.map_ofFn,List.ofFn_get]

theorem wires_digits (π : E ≃ Port s j) (w : Fin r)
    {c : E → L} (x : Choice d c)
    (y : Values (fun i => d (C i)) s j)
    (hy : ∀ e, (y (π e)).val = (x e).val) :
    digits (promote d C (s (j w)) (fun k => y ⟨w,k⟩)) =
      (wires π w).map (fun e => (x e).val) := by
  rw [digits_promote,digits,wires,List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  exact (congrArg (fun p => (y p).val) (π.apply_symm_apply ⟨w,k⟩)).symm.trans
    (hy (π.symm ⟨w,k⟩))

variable (B : Placement (fun i => d (C i)) s t j F) (i : Fin n)

def inputs : Position F ≃ Port s j :=
  (Equiv.sigmaCongrRight (F.perm i)).trans B.inputs

def edge (z : Position F) := C (B.color z.1)

def graph : Wiring (Fin r) (Position F) where
  src z := (B.outputs z).1
  dst z := (inputs B i z).1

def chooseIndices : F.Word ≃ Choice d (edge B) :=
  (Equiv.piCurry (fun a (_ : Fin (F.size a)) => Fin (F.rank a))).symm.trans
    (Equiv.piCongrRight fun z => finCongr (B.dim z.1))

theorem in_labels (w : Fin r) :
    (s (j w)).map C = (wires (inputs B i) w).map (edge B) := by
  apply wires_labels
  intro e
  exact congrArg C (B.in_label ⟨e.1,F.perm i e.1 e.2⟩)

theorem out_labels (w : Fin r) :
    (t (j w)).map C = (wires B.outputs w).map (edge B) := by
  exact wires_labels _ _ fun e => congrArg C (B.out_label e)

theorem at_output (x : F.Word) (e : Position F) :
    ((splitPorts _ s t j (B.wired i x)).1 (B.outputs e)).val =
      (chooseIndices B x e).val := by
  change (B.unpackOut x (B.outputs e)).val = (chooseIndices B x e).val
  simp only [Placement.unpackOut,unpack,Equiv.trans_apply,Equiv.piCongr_apply_apply,
    finCongr_apply]
  rfl

theorem at_input (x : F.Word) (e : Position F) :
    ((splitPorts _ s t j (B.wired i x)).2 (inputs B i e)).val =
      (chooseIndices B x e).val :=
  (B.matching i x e).symm.trans (at_output B i x e)

theorem from_inputs (w : Fin r) (x : F.Word) :
    digits (promote d C (s (j w)) ((B.wired i x w).2)) =
      (wires (inputs B i) w).map (fun e => (chooseIndices B x e).val) :=
  wires_digits (inputs B i) w _ (splitPorts _ s t j (B.wired i x)).2 (at_input B i x)

theorem from_outputs (w : Fin r) (x : F.Word) :
    digits (promote d C (t (j w)) ((B.wired i x w).1)) =
      (wires B.outputs w).map (fun e => (chooseIndices B x e).val) :=
  wires_digits B.outputs w _ (splitPorts _ s t j (B.wired i x)).1 (at_output B i x)

end Numbering
end LeanK6.Ribbon
