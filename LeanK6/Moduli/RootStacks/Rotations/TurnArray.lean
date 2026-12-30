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

public import LeanK6.Moduli.RootStacks.Rotations.TurnCoarse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable {C D : Tree 3} {p q : ArrayAt 3 M}
local notation "h₃" => (by decide : 2 ≤ 3)


def cycle : Option (Fin 3) → Option (Fin 3)
  | none => some 0
  | some 0 => some 1
  | some 1 => some 2
  | some 2 => none

def pick : Index 3 → Index 3
  | .inl i => .inl (cycle i)
  | .inr V => .inr (revCut V)

theorem pick_live (k : Index 3) : Live (flipTree C) k ↔ Live C (pick k) := by
  rcases k with i|V
  · exact Iff.rfl
  · exact unflip_vertex _

def common (p : ArrayAt 3 M) := p 0 0 * p 0 1 * p 0 2

def diagonal (p : ArrayAt 3 M) : Fin 3 → M
  | 0 => p 0 0 * p 1 1 * p 0 1 ^ 2
  | 1 => p 0 0 * p 2 2 * p 0 2 ^ 2
  | 2 => p 0 0

def motion (p : ArrayAt 3 M) : ArrayAt 3 M :=
  array (fun A => atDist p (revDist A) / common p) (diagonal p)

theorem motion_diag (p : ArrayAt 3 M) (i : Fin 3) : motion p i i = diagonal p i :=
  array_diag _ _ _

theorem motion_edge (p : ArrayAt 3 M) (A : Distance 3) :
    atDist (motion p) A = atDist p (revDist A) / common p := array_edge _ _ _

theorem motion_map (p : ArrayAt 3 M) (f : M →* N) (i j : Fin 3) :
    f (motion p i j) = motion (fun i j => f (p i j)) i j := by
  by_cases h : i = j
  · subst j
    rw [motion_diag,motion_diag]
    fin_cases i <;> simp [diagonal]
  change f (atDist (motion p) ⟨i,j,h⟩) = atDist (motion _) ⟨i,j,h⟩
  rw [motion_edge,motion_edge]
  simp only [common,atDist,map_mul,map_div]

def action : ArrayAt 3 M →* ArrayAt 3 M where
  toFun := motion
  map_one' := by
    funext i j
    by_cases h : i = j
    · subst j
      rw [motion_diag]
      fin_cases i <;> simp [diagonal]
    change atDist (motion (1 : ArrayAt 3 M)) ⟨i,j,h⟩ = 1
    rw [motion_edge]
    simp [common,atDist]
  map_mul' p q := by
    funext i j
    change motion _ i j = motion p i j * motion q i j
    by_cases h : i = j
    · subst j
      rw [motion_diag,motion_diag,motion_diag]
      fin_cases i <;> simp [diagonal,mul_pow] <;> ac_rfl
    change atDist (motion _) ⟨i,j,h⟩ = atDist (motion p) ⟨i,j,h⟩ * atDist (motion q) ⟨i,j,h⟩
    rw [motion_edge,motion_edge,motion_edge]
    simp only [atDist,common,Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
    ac_rfl

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
