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

public import LeanK6.Moduli.RootStacks.Rotations.TurnMarks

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

local instance : Fact (2 ≤ 3) := ⟨h₃⟩

theorem uniform_mark (u : Uniform C p) (i : Option (Fin 3)) :
    signal (flipTree C) (motion p) (.inl i) =
      signal C p (.inl (cycle i)) := by
  cases i with
  | none =>
    change marking (flipTree C) (motion p) none = (p 0 0 * marking C p (some 0))⁻¹
    rw [mark_motion u, m0 u]
    change marking C p none / common p = _
    rw [common]
    simp [div_eq_mul_inv,mul_assoc,mul_comm]
  | some i =>
    change (motion p i i * marking (flipTree C) (motion p) (some i))⁻¹ = _
    rw [motion_diag,mark_motion u,common]
    fin_cases i
    · change (p 0 0 * p 1 1 * p 0 1 ^ 2 * (marking C p (some 2) / _))⁻¹ =
        (p 1 1 * marking C p (some 1))⁻¹
      rw [m2 u,m1 u]
      simp [div_eq_mul_inv,pow_two,mul_assoc,mul_comm,mul_left_comm]
    · change (p 0 0 * p 2 2 * p 0 2 ^ 2 * (marking C p (some 1) / _))⁻¹ =
        (p 2 2 * marking C p (some 2))⁻¹
      rw [m1 u,m2 u]
      simp [div_eq_mul_inv,pow_two,mul_assoc,mul_comm,mul_left_comm]
    · change (p 0 0 * (marking C p (some 0) / _))⁻¹ = marking C p none
      rw [m0 u]
      simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem same_low (V : (flipTree C).Node) :
    (revDist (axis V).low).Same (axis (unflipNode V)).low C.classOf := by
  rw [Distance.Same,distance_locus]
  exact (congrArg reverse (axis V).below.domain).trans (axis (unflipNode V)).below.domain.symm

theorem same_high (V : (flipTree C).Node) :
    (revDist (axis V).high).Same (axis (unflipNode V)).high C.classOf := by
  rw [Distance.Same,distance_locus]
  exact (congrArg reverse (axis V).above.domain).trans
    ((parent V).symm.trans (axis (unflipNode V)).above.domain.symm)

theorem uniform_node (u : Uniform C p) (V : (flipTree C).Node) :
    nodeValue (motion p) V = nodeValue p (unflipNode V) := by
  rw [nodeValue,nodeValue,motion_edge,motion_edge,div_div_div_cancel_right,
    u (same_low V),u (same_high V)]


theorem uniform_signal (u : Uniform C p) (k : Index 3) :
    signal (flipTree C) (motion p) k = signal C p (pick k) := by
  rcases k with i|V
  · exact uniform_mark u i
  by_cases b : V.val ∈ (flipTree C).vertices
  · rw [pick,signal_node (V:=V.strand b) _ rfl,signal_node (V:=unflipNode (V.strand b)) _ rfl]
    exact uniform_node u _
  rw [pick,signal,signal,dite_eq_right b,dite_eq_right (show (revCut V).val ∉ C.vertices from mt (unflip_vertex V.val).mpr b)]

def correction (C : Tree 3) (a p : ArrayAt 3 M) (k : Index 3) : M :=
  signal (flipTree C) (rotateArray a p) k / signal C p (pick k)

theorem correction_eq (a : ArrayAt 3 M) (u : Uniform C (p / q)) (k : Index 3) :
    correction C a p k = correction C a q k := by
  apply div_eq_one.mp
  rw [correction,correction,div_div_div_comm,← signal_div,← signal_div,rotate_div,
    uniform_signal u,div_self']

theorem correction_map (C : Tree 3) (a p : ArrayAt 3 M) (f : M →* N) (k : Index 3) :
    f (correction C a p k) =
      correction C (fun i j => f (a i j)) (fun i j => f (p i j)) k := by
  simp only [correction,map_div,signal_map,rotate_map]

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
