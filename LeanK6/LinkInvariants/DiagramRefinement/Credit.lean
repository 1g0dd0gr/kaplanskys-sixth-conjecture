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

public import LeanK6.LinkInvariants.HeightIntervals.Single
public import LeanK6.LinkInvariants.HeightIntervals.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Refinement
open LinkPosition Slabs Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

variable {W : Type*} {τ : Equiv.Perm W} {π : W → V}
    {α β γ φ ψ χ : W → ℝ} {d : ℤ} {w : W}
open Layering

open Braiding LeanK6.Statements.Links CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type} {color : V → C} {K D : V → ℤ} {L H : W → ℤ}
    {s r : List V} {s' r' : List W} {es : List (Event V)} {fs : List (Event W)}

def companion (τ : Equiv.Perm W) (β : W → ℝ) (w : W) : W :=
  if up τ β w then τ.symm w else τ w

def credit (τ : Equiv.Perm W) (β : W → ℝ) (π : W → V) (K : V → ℤ) (w : W) : ℤ :=
  if π w = π (companion τ β w) then 0 else K (π w)

theorem credit_id (s : NoShort σ) (y : V → ℝ) (K : V → ℤ) : credit σ y id K = K := by
  funext i
  cases e : up σ y i <;> simp [credit,companion,e,s.step i,(s.pred i).symm]

theorem credit_birth {i j : W} (h : Kind τ β w (.birth w i j)) :
    companion τ β i = j ∧ companion τ β j = i := by
  cases h with
  | birth _ _ inc p n =>
    rcases inc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [companion,p,n]

theorem credit_pass {i j : W} (h : Kind τ β w (.pass w i j)) :
    companion τ β j = i := by
  cases h with
  | ascending p n | descending p n => simp [companion,p,n]

inductive Effect (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (K : V → ℤ) :
    List V → List V → {U T : Row C} → (U ⟶ T) → Prop where
  | identity (s : List V) {U T : Row C} {f : U ⟶ T}
      (h : Matches f (𝟙 (wiresAt σ y color s))) : Effect σ y color K s s f
  | birth (i j : V) {U T : Row C} {f : U ⟶ T}
      (h : Matches f (cup (color i) (up σ y i) ≫
        (Turn.power (color i) (up σ y i) (K i) ⊚ Turn.power (color i) (!up σ y i) (K j)))) :
      Effect σ y color K [] [i,j] f
  | death (i j : V) {U T : Row C} {f : U ⟶ T}
      (h : Matches f (cap (color j) (up σ y j))) : Effect σ y color K [i,j] [] f
  | pass (i j : V) {U T : Row C} {f : U ⟶ T}
      (n : i ≠ j) (h : Matches f (Turn.power (color i) (up σ y i) (K j))) :
      Effect σ y color K [i] [j] f

theorem Effect.agree {U T U' T' : Row C} {f : U ⟶ T} {g : U' ⟶ T'}
    (a : Effect σ y color K s r f) (b : Effect σ y color K s r g) : Matches f g := by
  cases a with
  | identity _ u =>
    cases b with
    | identity _ v => exact u.trans v.symm
    | pass _ _ n _ => exact (n rfl).elim
  | birth _ _ u => cases b with | birth _ _ v => exact u.trans v.symm
  | death _ _ u => cases b with | death _ _ v => exact u.trans v.symm
  | pass _ _ n u =>
    cases b with
    | identity => exact (n rfl).elim
    | pass _ _ _ v => exact u.trans v.symm

theorem map_wires (π : W → V) (o : ∀ w, up τ β w = up σ y (π w))
    (color : V → C) (s' : List W) :
    wiresAt τ β (color ∘ π) s' = wiresAt σ y color (s'.map π) := by
  induction s' with
  | nil => rfl
  | cons i r ih =>
    have e : strandAt τ β (color ∘ π) i = strandAt σ y color (π i) := by
      unfold strandAt
      rw [o]
      rfl
    exact congrArg₂ (· * ·) e ih

def Simple (σ : Equiv.Perm V) (y : V → ℝ) (es : List (Event V)) : Prop :=
  es = [] ∨ ∃ v m, es = [bare m] ∧ Kind σ y v m


theorem effect (o : ∀ w, up τ β w = up σ y (π w))
    (h : Simple τ β fs)
    {p} (a : Picture τ β (color ∘ π) (credit τ β π K) fs s' r' p) :
    Effect σ y color K (s'.map π) (r'.map π) (translate p) := by
  rcases h with rfl|⟨w,m,rfl,h⟩
  · cases a
    rw [wires]
    exact .identity _ (.id (map_wires π o color _))
  obtain ⟨rfl,rfl,f,g,_⟩ := on_step a
  cases m with
  | cross => cases h
  | birth b i j =>
    cases g with
    | cup _ _ _ _ hc ho =>
      cases h with
      | birth _ _ inc u v =>
        have k : Kind τ β w (.birth w i j) := .birth _ _ inc u v
        have n : π i ≠ π j := by
          intro e
          rw [o i,o j,e] at ho
          exact (Bool.not_eq_self _).mp ho.symm
        have H := compare_birth (color:=color ∘ π) (i:=i) (j:=j) (c:=color (π i)) (o:=up σ y (π i))
          rfl hc.symm (o i) (ho.trans (congrArg Bool.not (o i))) a
        rw [credit,credit,(credit_birth k).1,(credit_birth k).2,ite_eq_right n,ite_eq_right (Ne.symm n)] at H
        exact .birth _ _ H
  | death b i j =>
    exact .death (π i) (π j) (compare_death (color:=color ∘ π) (i:=i) (j:=j) rfl (o j) a)
  | pass b i j =>
    have g := compare_pass (color:=color ∘ π) (i:=i) (j:=j) (c:=color (π i)) rfl (o i) a
    have e : w = b := by cases h <;> rfl
    subst b
    rw [credit,credit_pass h] at g
    by_cases n : π i = π j
    · rw [ite_eq_left n.symm,Turn.zero] at g
      change Effect σ y color K [π i] [π j] _
      rw [← n]
      exact .identity _ g
    rw [ite_eq_right (Ne.symm n)] at g
    exact .pass _ _ n g

theorem simple_compare (o : ∀ w, up τ β w = up σ y (π w)) (sh : NoShort σ)
    (h : Simple σ y es) (k : Simple τ β fs)
    (l : s = s'.map π) (m : r = r'.map π)
    {p q} (a : Picture σ y color K es s r p)
    (b : Picture τ β (color ∘ π) (credit τ β π K) fs s' r' q) :
    Matches (translate p) (translate q) := by
  have A : Picture σ y (color ∘ id) (credit σ y id K) es s r p := by rw [credit_id sh]; exact a
  have g := effect (σ:=σ) (y:=y) (π:=id) (color:=color) (fun _ => rfl) h A
  rw [List.map_id,List.map_id] at g
  subst s r
  exact g.agree (effect o k b)

end LeanK6.Divisibility.Refinement
end

