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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocPairOut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open Moduli.RootCurve
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
local notation "O" => complexPoint
variable [hn : Fact (2 ≤ n)]


theorem readAt_fork [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a)
    (p : Plan d t) (q : Plan d s) (X : ∀ i, On (d i) r O) (k : Index n) :
    (Framed.scale ((Plan.fork J p q).readAt X) k : ℂ) =
      (Framed.scale ((rule J r).comparison (p.stack X) (q.stack X)) k : ℂ) *
        (line J k).role.eval (fun i => (Framed.scale (p.readAt X) i : ℂ))
          (fun i => (Framed.scale (q.readAt X) i : ℂ)) := by
  exact congrArg (_ * ·) ((line J k).role.val (Framed.scale (p.readAt X))
    (Framed.scale (q.readAt X)))

theorem outgoing_fork [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s n a)
    (p : Plan d t) (q : Plan d s) (x : ∀ i, Reading (d i) r) (k : Index n) :
    ((Plan.fork J p q).outgoing x).scale k =
      (Framed.scale ((rule J r).comparison (p.stack (points x)) (q.stack (points x))) k : ℂ) *
        (line J k).role.eval (p.outgoing x).scale (q.outgoing x).scale :=
  pairOut_scale J (X:=p.stack (points x)) (Y:=q.stack (points x)) (p.outgoing x) (q.outgoing x) k

theorem combine_step (o : Role t s) {a b c : ℂ}
    {f f' g : Index t → ℂ} {u u' v : Index s → ℂ}
    (l : ∀ i, f' i = f i * g i) (d : ∀ i, u' i = u i * v i)
    (h : a = c * o.eval f' u') (e : b = c * o.eval f u) :
    a = b * o.eval g v := by rw [h,e,mul_assoc,Role.mul,funext l,funext d]

theorem outgoing_scale (P : Plan d n) (x : ∀ i, Reading (d i) r) (k : Index n) :
    (P.outgoing x).scale k = (Framed.scale (P.readAt (points x)) k : ℂ) *
      P.slots (fun i => (x i).realize.scale) k := by
  revert hn
  induction P with
  | leaf i =>
    intro
    exact (one_mul _).symm
  | fork J p q hp hq =>
    intro
    exact combine_step (line J k).role (fun i => hp i) (fun j => hq j)
      (outgoing_fork J p q x k) (readAt_fork J p q (points x) k)

def charts (X : ∀ i, On (d i) r O) := values X (𝟙 O) (support X)

theorem Same.component_scale [Finite ι] (e : P.Same Q) (X : ∀ i, On (d i) r O) (k : Index n)
    (b : Live (P.tree fun i => (charts X i).tree) k) :
    ((evaluateCurve n r).map (e.component X)).scale k * (Framed.scale (Q.readAt X) k : ℂ) =
      (Framed.scale (P.readAt X) k : ℂ) := by
  have h : frameHom _ _ ((roots n r).evaluate.map (e.component X)) ≫ Q.readAt X =
      P.readAt X ≫ e.bridge (charts X) :=
    e.read_component X (𝟙 O) (support X) ((roots n r).supported (P.stack X))
      ((roots n r).supported (Q.stack X))
  have t := congrArg (fun f => Framed.scale f k) h
  have d : Framed.scale (e.bridge (charts X)) k = 1 :=
    e.iso_scale (fun i => (charts X i).value) k b
  rw [Framed.scale_comp,Framed.scale_comp,d,mul_one] at t
  exact congrArg Units.val t

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
