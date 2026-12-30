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

public import LeanK6.LinkInvariants.RibbonTangles.Circuit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Joining distinct components along a single cable (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors LeanK6.IntegralTensors.Orbit


variable {I : Type*} {K : Type*} {V E : Type}
    {d : I → ℕ} {c : E → I} {G : Wiring V E}
    {D : Diag K d} {S R : Finset V} {T u v : List E} {e : E}

/-- The positions at an end of a diagram after joining the pairs in T. -/
structure Ends (f : E → V) (S : Finset V) (T l : List E) : Prop where
  nodup : l.Nodup
  mem : ∀ e, e ∈ l ↔ f e ∈ S ∧ e ∉ T

namespace Ends
variable {f : E → V}

theorem ignore (hu : Ends f S T u) (he : f e ∉ S) : Ends f S (e :: T) u := by
  refine ⟨hu.nodup, fun a => ?_⟩
  by_cases h : a = e
  · subst a
    simp [hu.mem,he]
  · simp [hu.mem,h]

theorem ignore_many (hu : Ends f S [] u) (he : ∀ e ∈ T, f e ∉ S) : Ends f S T u := by
  refine ⟨hu.nodup, fun a => ?_⟩
  rw [hu.mem]
  exact ⟨fun h => ⟨h.1,fun k => he a k h.1⟩,fun h => ⟨h.1,by simp⟩⟩

theorem erase [DecidableEq E] (hu : Ends f S T u) (e : E) :
    Ends f S (e :: T) (u.erase e) := by
  refine ⟨hu.nodup.erase _,fun a => ?_⟩
  rw [hu.nodup.mem_erase_iff,hu.mem,List.mem_cons]
  tauto

theorem append [DecidableEq V] (hu : Ends f S T u) (hv : Ends f R T v)
    (hd : Disjoint S R) : Ends f (S ∪ R) T (u ++ v) := by
  constructor
  · refine List.nodup_append.mpr ⟨hu.nodup,hv.nodup,?_⟩
    intro a ha b hb hab
    subst b
    exact Finset.disjoint_left.mp hd ((hu.mem _).mp ha).1 ((hv.mem _).mp hb).1
  · intro a
    rw [List.mem_append,hu.mem,hv.mem,Finset.mem_union]
    tauto

end Ends

/-- The diagram on a set of vertices with T already joined. -/
def Piece (G : Wiring V E) (D : Diag K d) (c : E → I) (S : Finset V)
    (T : List E) (A : Chart K d c) : Prop :=
  ∃ u v, Ends G.dst S T u ∧ Ends G.src S T v ∧ Shows D c u v A

def Network (G : Wiring V E) (D : Diag K d) (c : E → I)
    (A : Entries V (Index d c) K) : Prop :=
  ∀ w, Piece G D c {w} [] (A w)

variable {A B : Chart K d c}

theorem Network.uses {F : Entries V (Index d c) K} (h : Network G D c F) :
    UsesPorts G F := by
  intro w x x' y y' hx hy
  obtain ⟨u,v,hu,hv,ha⟩ := h w
  exact ha.uses (fun a hm => hx a (Finset.mem_singleton.mp ((hu.mem _).mp hm).1))
    (fun a hm => hy a (Finset.mem_singleton.mp ((hv.mem _).mp hm).1))

theorem Network.outside {F : Entries V (Index d c) K} (h : Network G D c F)
    {w : V} (hs : G.src e ≠ w) (ht : G.dst e ≠ w)
    [DecidableEq E] (x : Choice d c) (i : Index d c e) :
    F w (Function.update x e i) (Function.update x e i) = F w x x := by
  apply h.uses
  · intro a ha
    exact Function.update_of_ne (show a ≠ e from fun h => ht (h ▸ ha)) _ _
  · intro a ha
    exact Function.update_of_ne (show a ≠ e from fun h => hs (h ▸ ha)) _ _

namespace Piece

theorem away (h : Piece G D c R [] A) (hi : ∀ a ∈ T, G.src a ∈ S ∧ G.dst a ∈ S)
    (hd : Disjoint S R) : Piece G D c R T A := by
  obtain ⟨u,v,hu,hv,ha⟩ := h
  refine ⟨u,v,hu.ignore_many ?_,hv.ignore_many ?_,ha⟩
  · exact fun a h => Finset.disjoint_left.mp hd (hi a h).2
  · exact fun a h => Finset.disjoint_left.mp hd (hi a h).1

variable [Field K] [DecidableEq V] [DecidableEq E] {N : ℕ} {Allowed : K → Prop}

/-- Bring the joining ports to the front by whole-cable crossings. -/
theorem splice_along (hA : Piece G D c S T A) (hB : Piece G D c R T B)
    (κ : Calculus D N Allowed) (hd : Disjoint S R)
    (he : e ∉ T) (hs : G.src e ∈ S) (ht : G.dst e ∈ R) :
    Piece G D c (S ∪ R) (e :: T) (splice e A B) ∧
      ∀ x, splice e A B x x = ∑ i : Index d c e,
        A (Function.update x e i) (Function.update x e i) *
        B (Function.update x e i) (Function.update x e i) := by
  obtain ⟨u,v,hu,hv,ha⟩ := hA
  obtain ⟨w,z,hw,hz,hb⟩ := hB
  have h1 := Finset.disjoint_left.mp hd hs
  have h2 := Finset.disjoint_left.mp hd.symm ht
  have h₁ := κ.reorder ha (.refl _) (List.perm_cons_erase ((hv.mem e).mpr ⟨hs,he⟩))
  have h₂ := κ.reorder hb (List.perm_cons_erase ((hw.mem e).mpr ⟨ht,he⟩)) (.refl _)
  constructor
  · exact ⟨_,_,(hu.ignore h2).append (hw.erase e) hd,(hv.erase e).append (hz.ignore h1) hd,
      κ.join h₁ h₂ hv.nodup.not_mem_erase hw.nodup.not_mem_erase⟩
  · intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · apply ha.uses _ (fun _ _ => rfl)
      intro a hm
      exact (Function.update_of_ne
        (show a ≠ e from fun h => h2 (h ▸ ((hu.mem _).mp hm).1)) _ _).symm
    · apply hb.uses (fun _ _ => rfl)
      intro a hm
      exact (Function.update_of_ne
        (show a ≠ e from fun h => h1 (h ▸ ((hz.mem _).mp hm).1)) _ _).symm

theorem merge (hA : Piece G D c S T A) (hB : Piece G D c R T B)
    (κ : Calculus D N Allowed) (hd : Disjoint S R) (he : e ∉ T)
    (hor : (G.src e ∈ S ∧ G.dst e ∈ R) ∨ (G.src e ∈ R ∧ G.dst e ∈ S)) :
    ∃ C, Piece G D c (S ∪ R) (e :: T) C ∧
      ∀ x, C x x = ∑ i : Index d c e,
        A (Function.update x e i) (Function.update x e i) *
        B (Function.update x e i) (Function.update x e i) := by
  rcases hor with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact ⟨_, hA.splice_along hB κ hd he hs ht⟩
  obtain ⟨h,hval⟩ := hB.splice_along hA κ hd.symm he hs ht
  rw [Finset.union_comm]
  refine ⟨_,h,fun x => ?_⟩
  rw [hval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Piece
end LeanK6.Ribbon
