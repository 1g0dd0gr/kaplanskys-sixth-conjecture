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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocDetect
public import LeanK6.Moduli.RootStacks.Equations.SewGlue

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
    {T : ∀ i, Tree (d i)} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]

def frame (x : ∀ i, Frame (T i) r R) : {n : ℕ} → (P : Plan d n) → Frame (P.tree T) r R
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => Sew.glue J (p.frame x) (q.frame x)

theorem frame_base (P : Plan d n) (x : ∀ i, Frame (T i) r R) :
    (P.frame x).base = P.shape (fun i => (x i).base) := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq => exact congrArg₂ (weld (grafted J _ _)) hp hq

theorem frame_coeff (P : Plan d n) (x : ∀ i, Frame (T i) r R) :
    (P.frame x).coeff =
      fun k => P.adjust (fun i => (x i).base) k * P.slots (fun i => (x i).coeff) k := by
  induction P with
  | leaf i => exact funext fun _ => (one_mul _).symm
  | fork J p q hp hq =>
    funext k
    simp only [frame, Sew.glue, adjust, slots, weaveSlots, frame_base, hp, hq, mul_assoc, Role.mul]

theorem frame_section (P : Plan d n) (x : ∀ i, Frame (T i) r R) :
    (P.frame x).sectionVal = P.slots fun i => (x i).sectionVal := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq => exact funext fun k => congrArg₂ (line J k).role.eval hp hq

theorem frame_push (P : Plan d n) (x : ∀ i, Frame (T i) r R) (f : R →+* S) :
    (P.frame x).push f = P.frame (fun i => (x i).push f) := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    exact (Sew.glue_push J f (p.frame x) (q.frame x)).trans
      (congrArg₂ (Sew.glue J) hp hq)


open LeanK6.Divisibility.RootAlgebra.Frame
variable {U : ∀ i, Tree (d i)} {x : ∀ i, Frame (T i) r R}
    {y : ∀ i, Frame (U i) r R} [∀ i, Fact (2 ≤ d i)]

def arrow (f : ∀ i, Transport (x i) (y i)) :
    {n : ℕ} → (P : Plan d n) → [Fact (2 ≤ n)] → Transport (P.frame x) (P.frame y)
  | _, .leaf i, _ => f i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q, _ => Sew.map J (p.arrow f) (q.arrow f)

theorem arrow_scale [hn : Fact (2 ≤ n)] (P : Plan d n) (f : ∀ i, Transport (x i) (y i)) :
    (P.arrow f).scale = P.slots (fun i => (f i).scale) := by
  revert hn
  induction P with
  | leaf i => intro; rfl
  | fork J p q hp hq =>
    intro
    exact funext fun k => congrArg₂ (line J k).role.eval hp hq


variable [Fact (2 ≤ n)]

theorem arrow_id (P : Plan d n) (x : ∀ i, Frame (T i) r R) :
    P.arrow (fun i => Transport.id (x i)) = Transport.id (P.frame x) := by
  refine Transport.ext fun k => ?_
  rw [arrow_scale]
  exact congrFun P.slots_one k

theorem arrow_join {V : ∀ i, Tree (d i)} {z : ∀ i, Frame (V i) r R} (P : Plan d n)
    (f : ∀ i, Transport (x i) (y i)) (g : ∀ i, Transport (y i) (z i)) :
    P.arrow (fun i => (f i).join (g i)) = (P.arrow f).join (P.arrow g) := by
  refine Transport.ext fun k => ?_
  simp only [Transport.join,arrow_scale]
  exact congrFun (P.slots_mul _ _) k

theorem arrow_push (P : Plan d n) (f : ∀ i, Transport (x i) (y i)) (φ : R →ₐ[ℂ] S) :
    (Transport.push φ (P.arrow f)).cast (P.frame_push x φ.toRingHom)
      (P.frame_push y φ.toRingHom) = P.arrow (fun i => Transport.push φ (f i)) := by
  refine Transport.ext fun k => ?_
  rw [Transport.scale_cast,arrow_scale]
  simp only [Transport.push, arrow_scale]
  exact congrFun (P.slots_map _ (Units.map φ.toMonoidHom)) k

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
