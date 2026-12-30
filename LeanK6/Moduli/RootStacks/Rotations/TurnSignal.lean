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

public import LeanK6.Moduli.RootStacks.Rotations.TurnArray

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

def rotateArray (a : ArrayAt 3 M) (p : ArrayAt 3 M) :=
  fun i j => if i = j then motion p i j else
    (a i j / a i.rev j.rev) * motion p i j

theorem rotate_edge (a p : ArrayAt 3 M) (A : Distance 3) :
    atDist (rotateArray a p) A =
      (atDist a A / atDist a (revDist A)) * (atDist p (revDist A) / common p) := by
  rw [atDist,rotateArray,ite_eq_right A.ne]
  exact congrArg (_ * ·) (motion_edge p A)

theorem rotate_map (a p : ArrayAt 3 M) (f : M →* N) (i j : Fin 3) :
    f (rotateArray a p i j) =
      rotateArray (fun i j => f (a i j)) (fun i j => f (p i j)) i j := by
  rw [rotateArray,rotateArray]
  split <;> simp only [motion_map,map_div,map_mul]

theorem rotate_div (a p q : ArrayAt 3 M) :
    rotateArray a p / rotateArray a q = motion (p / q) := by
  refine Eq.trans ?_ (map_div (action (M:=M)) p q).symm
  funext i j
  change rotateArray a p i j / rotateArray a q i j = motion p i j / motion q i j
  rw [rotateArray,rotateArray]
  split
  · rfl
  · rw [mul_div_mul_left_eq_div]

theorem signal_map [Fact (2 ≤ m)] (T : Tree m) (p : ArrayAt m M)
    (f : M →* N) (k : Index m) :
    f (signal T p k) = signal T (fun i j => f (p i j)) k := by
  rcases k with (_|i)|V
  · rfl
  · rw [signal,signal,map_inv,map_mul]
    rfl
  rw [signal,signal]
  split
  · exact map_div _ _ _
  · exact map_one _

def measurement [Fact (2 ≤ m)] (T : Tree m) (k : Index m) : ArrayAt m M →* M where
  toFun p := signal T p k
  map_one' := by
    rcases k with (_|i)|V <;> simp [signal,atDist,nodeValue]
  map_mul' p q := by
    rcases k with (_|i)|V
    · rfl
    · simp only [signal,atDist,Pi.mul_apply,mul_inv_rev]
      ac_rfl
    rw [signal,signal,signal]
    split
    · exact (div_mul_div_comm _ _ _ _).symm
    · exact (one_mul _).symm

theorem signal_div [Fact (2 ≤ m)] (T : Tree m) (p q : ArrayAt m M) (k : Index m) :
    signal T (p / q) k = signal T p k / signal T q k :=
  map_div (measurement T k) p q

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
