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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocMonomial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

namespace Plan
variable {ι : Type} {d : ι → ℕ} {P Q : Plan d n}
    {T : ∀ i, Tree (d i)} {w : ∀ i, ArrayAt (d i) ℂˣ}
    [NeZero r] {x : ∀ i, Stable (d i) r} (h : ∀ i, x i ∈ (T i).vicinity)

def angles (h : ∀ i, x i ∈ (T i).vicinity) : {n : ℕ} → Plan d n → Index n → ℂˣ
  | _, .leaf _ => fun _ => 1
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => fun k =>
    factor (p.belongs h) (q.belongs h) ((line J k).corr (grafted J _ _)) *
      weaveSlots J (p.angles h) (q.angles h) k

include h in
theorem adapted (P : Plan d n) (b : ∀ i, Adapted (T i) (x i) (w i)) :
    Adapted (P.tree T) (P.stable x) (P.array w) := by
  induction P with
  | leaf i => exact b i
  | fork J p q hp hq =>
    exact Adapted.combine (grafted J _ _) (p.belongs h) (q.belongs h) hp hq

theorem angular [∀ i, Fact (2 ≤ d i)] [hn : Fact (2 ≤ n)] (P : Plan d n)
    {f : ∀ i, Index (d i) → ℂˣ} (b : ∀ i, Adapted (T i) (x i) (w i))
    (v : ∀ i, Records (T i) (w i) (f i)) :
    Records (P.tree T) (P.array w) (fun k => P.angles h k * P.slots f k) := by
  revert hn
  induction P with
  | leaf i =>
    intro _ k hk
    exact (one_mul _).trans (v i k hk)
  | fork J p q hp hq =>
    intro _ k hk
    refine Eq.trans ?_ (Refinement.transfer (grafted J _ _)
      (Adapted.fits J (p.belongs h) (q.belongs h) (p.adapted h b) (q.adapted h b)) hp hq k hk)
    simp only [angles, slots, weaveSlots, mul_assoc, Role.mul]

theorem Same.angle_div [∀ i, Fact (2 ≤ d i)] [Fact (2 ≤ n)] (e : Same P Q)
    (k : Index n) (b : Live (P.tree T) k) :
    (↑(P.angles h k / Q.angles h k) : ℂ) =
      rescale Fact.out (Q.tree T) (P.tree T) (P.stable x) k := by
  choose w hw using fun i => has_adapted (h i)
  let f := fun i => signal (T i) (w i)
  have v : ∀ i, Records (T i) (w i) (f i) := fun _ _ _ => rfl
  have d := compare_lifts (e.tree T) (P.adapted h hw) (e.array w)
    (P.angular h hw v) (Q.angular h hw v) b
  rwa [e.slots T f k b,mul_div_mul_right_eq_div] at d

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
