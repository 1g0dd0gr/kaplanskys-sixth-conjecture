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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocCorrect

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

def shape (x : ∀ i, Coarse (T i) R) : {n : ℕ} → (P : Plan d n) → Coarse (P.tree T) R
  | _, .leaf i => x i
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => weld (grafted J _ _) (p.shape x) (q.shape x)

def adjust (x : ∀ i, Coarse (T i) R) : {n : ℕ} → Plan d n → Index n → Rˣ
  | _, .leaf _ => fun _ => 1
  | _, @Plan.fork _ _ _t _s _n _a _ht _hs _hn J p q => fun k =>
      ((line J k).corr (grafted J (p.tree T) (q.tree T))).val (p.shape x) (q.shape x) *
        weaveSlots J (p.adjust x) (q.adjust x) k

theorem shape_map (P : Plan d n) (x : ∀ i, Coarse (T i) R) (f : R →+* S) :
    (P.shape x).push f = P.shape (fun i => (x i).push f) := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    exact (weld_map (grafted J _ _) f (p.shape x) (q.shape x)).trans
      (congrArg₂ (weld (grafted J _ _)) hp hq)

theorem shape_complex (P : Plan d n) (x : ∀ i, Coarse (T i) ℂ) :
    (P.shape x).curve = P.coarse (fun i => (x i).curve) := by
  induction P with
  | leaf i => rfl
  | fork J p q hp hq =>
    exact (weld_complex (grafted J _ _) (p.shape x) (q.shape x)).trans (congrArg₂ (clutch J) hp hq)

theorem adjust_map (P : Plan d n) (x : ∀ i, Coarse (T i) R) (f : R →+* S) :
    Units.map f.toMonoidHom ∘ P.adjust x = P.adjust (fun i => (x i).push f) := by
  induction P with
  | leaf i => exact funext fun _ => map_one _
  | fork J p q hp hq =>
    funext k
    rw [Function.comp_apply,adjust,adjust,map_mul,GluingFactor.natural,
      p.shape_map,q.shape_map,weaveSlots,Role.map,hp,hq]
    rfl

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
