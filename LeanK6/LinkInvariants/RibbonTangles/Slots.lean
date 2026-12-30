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

public import LeanK6.InvariantTensors.Contractions.Assemble
public import LeanK6.InvariantTensors.Contractions.Meridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Port assignments and iterated contraction of distinct wires (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


variable {I : Type*} {E E' : Type} {K : Type*} [Field K]

abbrev Index (d : I → ℕ) (c : E → I) (e : E) := Fin (d (c e))
abbrev Choice (d : I → ℕ) (c : E → I) := ∀ e, Index d c e
abbrev Chart (K : Type*) (d : I → ℕ) (c : E → I) := Choice d c → Choice d c → K
abbrev Array (K : Type*) (d : I → ℕ) (s t : List I) :=
  WordIndex d t → WordIndex d s → K

variable {d : I → ℕ} {c : E → I}

/-- Split off the cable in the first coordinate. -/
def splitHead (d : I → ℕ) (a : I) (l : List I) :
    Fin (d a) × WordIndex d l ≃ WordIndex d (a :: l) :=
  Fin.consEquiv (fun i : Fin (l.length+1) => Fin (d ((a :: l).get i)))

def pick (d : I → ℕ) (c : E → I) : (l : List E) → Choice d c → WordIndex d (l.map c)
  | [], _ => fun i => Fin.elim0 i
  | e :: l, x => splitHead d (c e) (l.map c) (x e,pick d c l x)

theorem pick_congr {l : List E} {x y : Choice d c} (h : ∀ e ∈ l, x e = y e) :
    pick d c l x = pick d c l y := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := h e (List.mem_cons_self ..)
    have ht := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [pick,he,ht]

def digits {s : List I} (x : WordIndex d s) : List ℕ :=
  List.ofFn (fun i => (x i).val)

theorem digits_injective {s : List I} :
    Function.Injective (digits (d := d) (s := s)) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective h) i)

theorem digits_pick (l : List E) (x : Choice d c) :
    digits (pick d c l x) = l.map (fun e => (x e).val) := by
  induction l with
  | nil => simp [digits]
  | cons e l ih =>
    rw [digits,List.ofFn_succ]
    simp only [pick,splitHead,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,List.map_cons]
    exact congrArg (List.cons _) ih

variable [DecidableEq E]

theorem pick_update {l : List E} {e : E} (he : e ∉ l)
    (x : Choice d c) (i : Index d c e) :
    pick d c l (Function.update x e i) = pick d c l x := by
  apply pick_congr
  intro a ha
  exact Function.update_of_ne (show a ≠ e from fun h => he (h ▸ ha)) _ _

/-- Sum over the indices on a list of already joined pairs. -/
def sumWires (d : I → ℕ) (c : E → I) :
    List E → Choice d c → (Choice d c → K) → K
  | [], x, F => F x
  | e :: l, x, F => ∑ i : Index d c e, sumWires d c l (Function.update x e i) F

theorem sumWires_append (l m : List E) (x : Choice d c) (F : Choice d c → K) :
    sumWires d c (l ++ m) x F = sumWires d c l x (fun y => sumWires d c m y F) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append,sumWires,ih]

theorem sumWires_factor (l : List E) (x : Choice d c) (F G : Choice d c → K)
    (hg : ∀ e ∈ l, ∀ (y : Choice d c) i, G (Function.update y e i) = G y) :
    sumWires d c l x (fun y => F y * G y) = sumWires d c l x F * G x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [sumWires,sumWires,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih _ (fun e he => hg e (List.mem_cons_of_mem _ he)),hg e (List.mem_cons_self ..)]

theorem sumWires_congr {l : List E} {x : Choice d c} {F G : Choice d c → K}
    (h : ∀ y : Choice d c, (∀ e ∉ l, y e = x e) → F y = G y) :
    sumWires d c l x F = sumWires d c l x G := by
  induction l generalizing x with
  | nil => exact h x (fun _ _ => rfl)
  | cons e l ih =>
    rw [sumWires,sumWires]
    refine Finset.sum_congr rfl fun i _ => ih fun y hy => h y fun a ha => ?_
    obtain ⟨hne,ht⟩ := not_or.mp (mt List.mem_cons.mpr ha)
    rw [hy a ht,Function.update_of_ne hne]

theorem sumWires_pick (l : List E) (hl : l.Nodup) (x : Choice d c)
    (F : WordIndex d (l.map c) → K) :
    sumWires d c l x (fun y => F (pick d c l y)) = ∑ i, F i := by
  induction l generalizing x with
  | nil =>
    rw [sumWires]
    letI : Unique (WordIndex d (List.map c [])) :=
      ⟨⟨pick d c [] x⟩, fun _ => funext fun i => Fin.elim0 i⟩
    exact (Fintype.sum_unique F).symm
  | cons e l ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp hl
    refine Eq.trans ?_ ((splitHead d (c e) (l.map c)).sum_comp F)
    rw [sumWires,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih ht (Function.update x e i) (fun z => F (splitHead d (c e) (l.map c) (i,z)))]
    refine sumWires_congr fun y hy => ?_
    have h : y e = i := by rw [hy e he,Function.update_self]
    simp only [pick,h]

section Complete
variable [Fintype E]

open Classical in
theorem sumWires_pinned (l : List E) (hl : l.Nodup) (x : Choice d c) (F : Choice d c → K) :
    sumWires d c l x F =
      ∑ y, if (∀ e ∉ l, y e = x e) then F y else 0 := by
  classical
  induction l generalizing x with
  | nil =>
    rw [sumWires,Finset.sum_eq_single x]
    · simp
    · intro y _ hne
      exact ite_eq_right fun h => hne (funext fun e => h e (by simp))
    · simp
  | cons e l ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp hl
    simp only [sumWires,ih ht]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (y e)]
    · have hiff : (∀ a ∉ l, y a = Function.update x e (y e) a) ↔
          (∀ a ∉ e :: l, y a = x a) := by
        constructor
        · intro h a ha
          obtain ⟨hne,ht⟩ := not_or.mp (mt List.mem_cons.mpr ha)
          rw [h a ht,Function.update_of_ne hne]
        · intro h a ha
          by_cases heq : a = e
          · subst a
            rw [Function.update_self]
          rw [Function.update_of_ne heq]
          exact h a (by simp [heq,ha])
      simp only [hiff]
    · intro i _ hne
      apply if_neg
      intro h
      have h' := h e he
      rw [Function.update_self] at h'
      exact hne h'.symm
    · simp

theorem sumWires_complete (l : List E) (hl : l.Nodup) (hall : ∀ e, e ∈ l)
    (x : Choice d c) (F : Choice d c → K) :
    sumWires d c l x F = ∑ y, F y := by
  classical
  rw [sumWires_pinned l hl]
  refine Finset.sum_congr rfl fun y _ => ite_eq_left fun e h => False.elim (h (hall e))

end Complete
end LeanK6.Ribbon
