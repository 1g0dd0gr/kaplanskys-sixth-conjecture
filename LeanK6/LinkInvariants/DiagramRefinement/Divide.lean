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

public import LeanK6.LinkInvariants.DiagramRefinement.Segments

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

theorem restriction_eq {i' : ℤ} (h : ∀ w, only d (H w) = only i' (L w)) (s : List W) :
    Layering.restrict H (only d) s = Layering.restrict L (only i') s := by
  unfold Layering.restrict
  simp only [h]

theorem events_eq {i' : ℤ} (h : ∀ w, only d (H w) = only i' (L w)) (fs : List (Event W)) :
    restrictEvents H (only d) fs = restrictEvents L (only i') fs := by
  have k : selected H (only d) = selected L (only i') := by
    funext m
    cases m <;> simp [selected,h]
  have l : cut H (only d) = cut L (only i') := by
    funext e
    simp only [cut,restriction_eq h]
  rw [restrictEvents,restrictEvents,k,l]

theorem map_restrict (s' : List W) (π : W → V) (D : V → ℤ) (d : ℤ) :
    Layering.restrict D (only d) (s'.map π) =
      (Layering.restrict (D ∘ π) (only d) s').map π := by
  simp only [Layering.restrict,List.filter_map,Function.comp_def]

theorem map_port (o : ∀ w, up τ β w = up σ y (π w))
    (color : V → C) (D : V → ℤ) (s' : List W) :
    port σ y color D (s'.map π) = port τ β (color ∘ π) (D ∘ π) s' := by
  induction s' with
  | nil => rfl
  | cons i s ih =>
    have e : strandAt σ y color (π i) = strandAt τ β (color ∘ π) i := by
      unfold strandAt
      rw [o]
      rfl
    exact congrArg₂ Port.join (congrArg (Port.atom (D (π i))) e) ih

theorem match_diagram {A B E F : Port C} (a : Diagram A B) (b : Diagram E F)
    (p : A = E) (q : B = F) (h : ∀ i, Matches (a.atDepth i) (b.atDepth i)) :
    Matches a.full b.full := by
  subst E F
  exact .of_eq (Diagram.ext fun i => (h i).eq)

theorem by_layer (o : ∀ w, up τ β w = up σ y (π w)) (sh : NoShort σ)
    (a : s = s'.map π) (b : r = r'.map π)
    (m : ∀ e ∈ es, Respects D e.move) (n : ∀ e ∈ fs, Respects (D ∘ π) e.move)
    (f : ∀ i, Simple σ y (script (restrictEvents D (only i) es)))
    (g : ∀ i, Simple τ β (script (restrictEvents (D ∘ π) (only i) fs)))
    {p q} (u : Picture σ y color K es s r p)
    (v : Picture τ β (color ∘ π) (credit τ β π K) fs s' r' q) :
    Matches (translate p) (translate q) := by
  subst s r
  obtain ⟨F,hF,rF⟩ := u.layered m
  obtain ⟨G,hG,rG⟩ := v.layered n
  refine hF.symm.trans ((match_diagram F G (map_port o ..) (map_port o ..) ?_).trans hG)
  intro i
  obtain ⟨_,p₁,e₁⟩ := rF (only i)
  obtain ⟨_,p₂,e₂⟩ := rG (only i)
  exact e₁.trans ((simple_compare o sh (f i) (g i) (map_restrict ..)
    (map_restrict ..) p₁.script p₂.script).trans e₂.symm)

variable [Finite V] [Finite W]

theorem piece_simple (S : Strip σ x y z h X Y Z a b es)
    (u : SectionAt σ x y z a X Y Z a s) (v : SectionAt σ x y z b X Y Z b r)
    (o : up σ Y = up σ y) (d : ℤ) :
    Simple σ y (script (restrictEvents (depth σ x y z h) (only d) (portion a b es))) := by
  by_cases e : ∃ i, y i = h ∧ depth σ x y z h i = d ∧ y i ∈ Ioo a b
  · obtain ⟨i,k,j,g⟩ := e
    obtain ⟨m,t,r,_⟩ := S.one u v o k j g
    exact .inr ⟨i,m,t,r⟩
  exact .inl (S.none u v e)

theorem Finer.piece (g : Finer σ x y z τ α β γ π)
    (S : Strip τ α β γ h φ ψ χ a b fs)
    (u : SectionAt τ α β γ a φ ψ χ a s') (v : SectionAt τ α β γ b φ ψ χ b r')
    (o : up τ ψ = up τ β) (d : ℤ) :
    Simple τ β (script (restrictEvents ((depth σ x y z h) ∘ π) (only d) (portion a b fs))) := by
  have e : ∃ i : ℤ, ∀ w, only d (depth σ x y z h (π w)) = only i (depth τ α β γ h w) := by
    by_cases m : ∃ i, depth σ x y z h (π i) = d
    · obtain ⟨i,rfl⟩ := m
      exact ⟨depth τ α β γ h i,fun w => by simp [only,g.same_level]⟩
    obtain ⟨i,n⟩ := (Set.finite_range (depth τ α β γ h)).exists_notMem
    exact ⟨i,fun w => by
      simp [only,show depth σ x y z h (π w) ≠ d from fun e => m ⟨w,e⟩,
        show depth τ α β γ h w ≠ i from fun e => n ⟨w,e⟩]⟩
  obtain ⟨i,q⟩ := e
  rw [events_eq (H:=depth σ x y z h ∘ π) q]
  exact piece_simple S u v o _

end LeanK6.Divisibility.Refinement
end

