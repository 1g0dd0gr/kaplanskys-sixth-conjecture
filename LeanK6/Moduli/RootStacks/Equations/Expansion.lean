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

public import LeanK6.Moduli.RootStacks.Equations.PrincipalSmooth
public import LeanK6.Moduli.MarkedSpheres.Crossings
public import LeanK6.Moduli.MarkedSpheres.Dimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

abbrev Coordinates (T : Tree m) := T.Free ⊕ T.Node

theorem card_coordinates (T : Tree m) (hm : 2 ≤ m) :
    Fintype.card (Coordinates T) = m - 2 := by
  have e := T.dimension hm
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at e
  rw [Fintype.card_sum,e]

abbrev ForkIndex (T : Tree m) :=
  {a : T.Vertex × Fin m × Fin m // T.Fork a.1.val a.2.1 a.2.2}

def place (s : T.Free → R) (U : T.Vertex) (i : Fin m) : R :=
  let j := representative U i
  if j = second U then 1 else
  if h : Canonical U j ∧ j ≠ first U ∧ j ≠ second U then s ⟨U,j,h⟩ else 0

def spread (s : T.Free → R) (v : T.Node → R) (U : T.Vertex) (i : Fin m) : R :=
  place s U i + if h : ∃ V, Descendant U i V then
    v h.choose * spread s v h.choose.val i else 0
termination_by U.val.card
decreasing_by
  have e := h.choose_spec.1
  have up := T.parent_above h.choose
  rw [e] at up
  exact Finset.card_lt_card up

def width (s : T.Free → R) (V : T.Node) : R :=
  place s (T.parent V) (other V) - place s (T.parent V) (first V.val)

def discriminant (s : T.Free → R) (v : T.Node → R) : R :=
  ∏ j : ForkIndex T, (spread s v j.val.1 j.val.2.1 - spread s v j.val.1 j.val.2.2)

section
variable (f : R →+* S) (s : T.Free → R) (v : T.Node → R)

theorem place_map (U : T.Vertex) (i : Fin m) :
    f (place s U i) = place (f ∘ s) U i := by
  unfold place
  dsimp only
  split_ifs <;> simp

theorem width_map (V : T.Node) : f (width s V) = width (f ∘ s) V := by
  rw [width,map_sub,place_map,place_map,width]

theorem spread_map (U : T.Vertex) (i : Fin m) :
    f (spread s v U i) = spread (f ∘ s) (f ∘ v) U i := by
  rw [spread,spread,map_add,place_map]
  split
  next h => rw [map_mul,spread_map h.choose.val i]; rfl
  next => rw [map_zero]
termination_by U.val.card
decreasing_by
  rename_i h
  have e := h.choose_spec.1
  have up := T.parent_above h.choose
  rw [e] at up
  exact Finset.card_lt_card up

theorem discriminant_map : f (discriminant s v) = discriminant (f ∘ s) (f ∘ v) := by
  unfold discriminant
  rw [map_prod]
  exact Finset.prod_congr rfl (fun _ _ => by rw [map_sub,spread_map,spread_map])

theorem unit_discriminant : IsUnit (discriminant s v) ↔
    ∀ (U : T.Vertex) i j, T.Fork U.val i j → IsUnit (spread s v U i - spread s v U j) := by
  rw [discriminant,IsUnit.prod_iff]
  exact ⟨fun h U i j e => h ⟨(U,i,j),e⟩ (Finset.mem_univ _),
    fun h j _ => h _ _ _ j.property⟩
end

section
variable (s : T.Free → ℂ) (v : T.Node → ℂ)

theorem place_complex (U : T.Vertex) (i : Fin m) : place s U i = spot s U i := rfl

theorem spread_complex (U : T.Vertex) (i : Fin m) :
    spread s v U i = expand (s,v) U i := by
  rw [spread,expand,place_complex]
  split
  next h => rw [spread_complex h.choose.val i]
  next => rfl
termination_by U.val.card
decreasing_by
  rename_i h
  have e := h.choose_spec.1
  have up := T.parent_above h.choose
  rw [e] at up
  exact Finset.card_lt_card up

theorem width_complex (V : T.Node) : width s V = gap s V := rfl

theorem discriminant_complex : IsUnit (discriminant s v) ↔ (s,v) ∈ T.region := by
  rw [unit_discriminant]
  simp only [spread_complex,isUnit_iff_ne_zero,sub_ne_zero,region,Set.mem_ofPred_eq]

end

end LeanK6.Divisibility.RootAlgebra
end
