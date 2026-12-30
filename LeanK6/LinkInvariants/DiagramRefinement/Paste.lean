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

public import LeanK6.LinkInvariants.DiagramRefinement.Divide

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

def Across (σ : Equiv.Perm V) (x y z : V → ℝ) (τ : Equiv.Perm W)
    (α β γ φ ψ χ : W → ℝ) (π : W → V) (color : V → C) (K : V → ℤ)
    (es : List (Event V)) (fs : List (Event W)) (a b : ℝ) : Prop :=
  ∀ {s r s' r'}, SectionAt σ x y z a x y z a s → SectionAt σ x y z b x y z b r →
    SectionAt τ α β γ a φ ψ χ a s' → SectionAt τ α β γ b φ ψ χ b r' →
    ∀ {p q}, Picture σ y color K (portion a b es) s r p →
      Picture τ β (color ∘ π) (credit τ β π K) (portion a b fs) s' r' q →
      Matches (translate p) (translate q)

theorem Across.paste (g : Finer σ x y z τ α β γ π)
    (S : Trace σ x y z es) (T : Trace τ φ ψ χ fs)
    (ab : a < b) (bc : b < c) (e : Ordinary σ x y β b) (d : Controls τ α β γ b φ ψ χ b)
    (f : Across σ x y z τ α β γ φ ψ χ π color K es fs a b)
    (k : Across σ x y z τ α β γ φ ψ χ π color K es fs b c) :
    Across σ x y z τ α β γ φ ψ χ π color K es fs a c := by
  intro s r s' r' A B A' B' p q P Q
  have m := g.available e d
  obtain ⟨_,_,u,_,_,_,_,_,su⟩ := S.slice e.1
  obtain ⟨_,_,v,_,_,_,_,_,sv⟩ := T.slice m
  have h : SectionAt σ x y z b x y z b u := ⟨e.free,e.1,Controls.self ..,su⟩
  have h' : SectionAt τ α β γ b φ ψ χ b v := ⟨e.2,m,d,sv⟩
  obtain ⟨_,_,P₁,P₂,ep⟩ := split_picture S A.regular e.1 ab bc A.slice su P
  obtain ⟨_,_,Q₁,Q₂,eq⟩ := split_picture T A'.regular m ab bc A'.slice sv Q
  rw [translate_eq ep,translate_eq eq,Braiding.stack,Braiding.stack]
  exact (f A h A' h' P₁ Q₁).stack (k h B h' B' P₂ Q₂)

variable [Finite V] [Finite W]

theorem Finer.across (g : Finer σ x y z τ α β γ π) (S : Strip σ x y z h x y z a b es)
    (T : Strip τ α β γ h φ ψ χ a b fs)
    (u : Ordinary σ x y β a) (v : Ordinary σ x y β b) (o : up τ ψ = up τ β) :
    Across σ x y z τ α β γ φ ψ χ π color K es fs a b := by
  intro s r s' r' a b c d p q P Q
  exact by_layer g.orient g.source.short (a.slice.unique (g.original_slice u c))
    (b.slice.unique (g.original_slice v d)) S.respects
    (fun _ t => g.respects (T.respects _ t))
    (piece_simple S a b rfl) (g.piece T c d o) P Q

variable {I : Type*} {l : Filter I} {F G J : I → W → ℝ}

theorem Finer.connect (g : Finer σ x y z τ α β γ π) (r : Regular x y)
    (f : Tendsto F l (𝓝 α)) (j : Tendsto G l (𝓝 β)) (k : Tendsto J l (𝓝 γ))
    (color : V → C) (K : V → ℤ) (ab : a < b) (u : Ordinary σ x y β a) (v : Ordinary σ x y β b) :
    ∀ᶠ w in l, Regular (F w) (G w) → up τ (G w) = up τ β →
      ∀ {es fs}, Trace σ x y z es → Trace τ (F w) (G w) (J w) fs →
        Across σ x y z τ α β γ (F w) (G w) (J w) π color K es fs a b := by
  refine connect_open (P:=Ordinary σ x y β)
    (R:=fun a b => ∀ᶠ w in l, Regular (F w) (G w) → up τ (G w) = up τ β →
      ∀ {es fs}, Trace σ x y z es → Trace τ (F w) (G w) (J w) fs →
        Across σ x y z τ α β γ (F w) (G w) (J w) π color K es fs a b) ?_ ?_ ?_ ab u v
  · intro c U h
    obtain ⟨t,ht,lt,m⟩ := avoid_before ((critical_finite r g.source.short).union
      (Set.finite_range β)) (eventually_mem_set.mpr h)
    exact ⟨t,ht,lt,fun e => m (.inl e),fun i e => m (.inr ⟨i,e⟩)⟩
  · intro a b c ab bc _ e _ A B
    filter_upwards [A,B,eventually_controls g.target.height f j k (h:=b) tendsto_const_nhds]
      with w p q d r' o es fs S T
    exact Across.paste g S T ab bc e d (p r' o S T) (q r' o S T)
  intro h
  obtain ⟨a,b,hb,p⟩ := neighborhood g.target.height f j k h
  obtain ⟨c,d,hd,q⟩ := neighborhood (l₀:=l) g.source.height
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds h
  refine ⟨Ioo a b ∩ Ioo c d, isOpen_Ioo.inter isOpen_Ioo,⟨hb,hd⟩,?_⟩
  intro m hm n hn _ u v
  filter_upwards [p,q] with w pw qw r' o es fs S T
  exact g.across (h:=h) ⟨g.source,r,S,fun t ht => qw _ ⟨hm.2.1.trans_le ht.1,ht.2.trans_lt hn.2.2⟩⟩
    ⟨g.target,r',T,fun t ht => pw _ ⟨hm.1.1.trans_le ht.1,ht.2.trans_lt hn.1.2⟩⟩ u v o


theorem Finer.eventually_draw (g : Finer σ x y z τ α β γ π) (r : Regular x y)
    (f : Tendsto F l (𝓝 α)) (j : Tendsto G l (𝓝 β)) (k : Tendsto J l (𝓝 γ))
    (hc : ∀ i, color (σ i) = color i) (hc' : ∀ j, (color ∘ π) (τ j) = (color ∘ π) j)
    (K : V → ℤ) :
    ∀ᶠ w in l, ∀ r' : Regular (F w) (G w),
      Isotopic (correctedDiagram r g.source.short z hc K)
        (correctedDiagram r' g.target.short (J w) hc' (credit τ β π K)) := by
  obtain ⟨a,b,ab,m,n⟩ := enclose (Sum.elim y β)
  have l₁ (i : V) : a < y i := m (.inl i)
  have l₂ (i : W) : a < β i := m (.inr i)
  have r₁ (i : V) : y i < b := n (.inl i)
  have r₂ (i : W) : β i < b := n (.inr i)
  have u : Ordinary σ x y β a :=
    ⟨fun h => lt_irrefl _ (bounded_critical l₁ r₁ h).1,fun i => (l₂ i).ne'⟩
  have v : Ordinary σ x y β b :=
    ⟨fun h => lt_irrefl _ (bounded_critical l₁ r₁ h).2,fun i => (r₂ i).ne⟩
  obtain ⟨es,T,P⟩ := corrected_draws r g.source.short z hc K
  obtain ⟨l₃,r₃,pe⟩ := outer_cuts l₁ r₁ (Controls.self ..) (Controls.self ..) T
  filter_upwards [g.connect r f j k color K ab u v,eventually_oriented g.target.height j,
    eventually_controls g.target.height f j k (h:=a) tendsto_const_nhds,
    eventually_controls g.target.height f j k (h:=b) tendsto_const_nhds] with w h o ca cb r'
  obtain ⟨fs,S,Q⟩ := corrected_draws r' g.target.short (J w) hc' (credit τ β π K)
  obtain ⟨l₄,r₄,pf⟩ := outer_cuts l₂ r₂ ca cb S
  apply iso_of_translate
  apply Matches.eq
  apply h r' o T S l₃ r₃ l₄ r₄
  · rw [pe]; exact .twisted P
  rw [pf]
  exact Picture.reorient_closed (.twisted Q) o

end LeanK6.Divisibility.Refinement
end

