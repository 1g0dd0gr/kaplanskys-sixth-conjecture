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

public import LeanK6.Rigidity.PeriodMaps.Cochain
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

/-! Combinatorics for boundary detection on ordered spheres. The five
consecutive pairs at arity five and three disjoint consecutive pairs
from arity six suffice for the selected lifts. -/
noncomputable section
namespace LeanK6.PeriodMaps.Detection

open Four

variable {C J X G K E : Type*} [Group G] [MulAction G X] [Field K]
    [AddCommGroup E] [Module K E]

structure Selection (C J : Type*) where
  cut : J → Finset C
  pair : ∀ j, (cut j).card = 2
  avoid : ∀ a b : C, ∃ j, a ∉ cut j ∧ b ∉ cut j
  overlap : ∀ i j, i = j ∨ Disjoint (cut i) (cut j) ∨
    ∃ k, Disjoint (cut i) (cut k) ∧ Disjoint (cut k) (cut j)

def pentagon : Selection (Fin 5) (Fin 5) where
  cut i := {i, i+1}
  pair := by decide
  avoid := by decide
  overlap := by decide

def threePairs : Selection (Fin 6) (Fin 3) where
  cut := ![{0,1}, {2,3}, {4,5}]
  pair := by decide
  avoid := by decide
  overlap := by decide

def Selection.extend {C' : Type*} [Nonempty C] (s : Selection C J) (e : C ↪ C') :
    Selection C' J where
  cut i := (s.cut i).map e
  pair i := by rw [Finset.card_map, s.pair]
  avoid := by
    intro a b
    obtain ⟨j,ha,hb⟩ := s.avoid (Function.invFun e a) (Function.invFun e b)
    have h (x : C') (hx : Function.invFun e x ∉ s.cut j) : x ∉ (s.cut j).map e := by
      intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      rw [Function.leftInverse_invFun e.injective y] at hx
      exact hx hy
    exact ⟨j,h a ha,h b hb⟩
  overlap := by
    intro i j
    simp only [Finset.disjoint_map]
    exact s.overlap i j

def large (n : ℕ) (h : 6 ≤ n) : Selection (Fin n) (Fin 3) :=
  threePairs.extend (Fin.castLEEmb h)
theorem common_value (s : Selection C J) (U : J → Set X) (F : X → E)
    (meet : ∀ i j, Disjoint (s.cut i) (s.cut j) → (U i ∩ U j).Nonempty)
    (constant : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, F x = F y)
    (i j : J) (x : X) (hx : x ∈ U i) (y : X) (hy : y ∈ U j) : F x = F y := by
  rcases s.overlap i j with rfl|disj|⟨k,hik,hkj⟩
  · exact constant i x hx y hy
  · obtain ⟨z,hi,hj⟩ := meet i j disj
    exact (constant i x hx z hi).trans (constant j z hj y hy)
  · obtain ⟨u,hi,hku⟩ := meet i k hik
    obtain ⟨v,hkv,hj⟩ := meet k j hkj
    exact (constant i x hx u hi).trans
      ((constant k u hku v hkv).trans (constant j v hj y hy))

/-- For a primitive on the universal cover, the deck transformation law
and constancy on these lifts imply a common affine fixed point. -/
theorem principal_of_lifts [Nonempty J] (s : Selection C J)
    (loops : C → C → G)
    (generate : Subgroup.closure (Set.range (Function.uncurry loops)) = ⊤)
    (U : J → Set X) (inh : ∀ i, (U i).Nonempty)
    (meet : ∀ i j, Disjoint (s.cut i) (s.cut j) → (U i ∩ U j).Nonempty)
    (off : ∀ j a b, a ∉ s.cut j → b ∉ s.cut j → ∀ x ∈ U j, loops a b • x ∈ U j)
    (p : Period K G E) (F : X → E) (deck : ∀ g x, F (g • x) = p.act g (F x))
    (constant : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, F x = F y) :
    p.Principal := by
  obtain ⟨i⟩ := ‹Nonempty J›
  obtain ⟨x,hx⟩ := inh i
  apply p.principal_iff.mpr
  refine ⟨F x,p.fixed_of_generators generate ?_⟩
  rintro _ ⟨⟨a,b⟩,rfl⟩
  obtain ⟨j,ha,hb⟩ := s.avoid a b
  obtain ⟨y,hy⟩ := inh j
  have eq := common_value s U F meet constant i j x hx y hy
  change p.act (loops a b) (F x) = F x
  rw [eq, ← deck]
  exact constant j _ (off j a b ha hb y hy) y hy

end LeanK6.PeriodMaps.Detection
end
