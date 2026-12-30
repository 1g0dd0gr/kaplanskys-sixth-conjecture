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

public import LeanK6.Moduli.RootStacks.Equations.SewRoomContinuous

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open CategoryTheory Orbifold
open scoped CategoryTheory.Prod
open RootSpace
open Moduli.RootCurve

variable [NeZero r]
 
open Filter Topology
open LeanK6.PeriodMaps.Harmonic
open GroupoidEquivalence
variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)


theorem room_induction {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]
    {P : GroupoidEquivalence.Bridge A M} (W : P.Windows)
    [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space]
    [ContinuousConstSMul M.group M.space] (o : M.space)
    (B : ∀ (x y : P.X), (P.pt x ⟶ P.pt y) → Prop)
    (cross : ∀ x y (g : M.group) (e : g • P.over y = P.over x), B x y (P.cross e))
    (arc : ∀ x y (p : Path x y), B x y (P.arc p))
    (comp : ∀ x y z f g, B x y f → B y z g → B x z (f ≫ g))
    (x y : P.X) (f : P.pt x ⟶ P.pt y) : B x y f := by
  have straight (x y : P.X) : B x y (W.straight o x y) := by
    refine Bridge.Windows.pass W.U W.op (fun x => ⟨_,W.mem x⟩)
      (fun x y => B x y (W.straight o x y)) ?_ ?_ x y
    · intro x y p i h
      obtain ⟨a,b⟩ := Bridge.path_endpoints p h
      rw [W.straight_edge o a b]
      exact comp _ _ _ _ _ (cross _ _ 1 _) (comp _ _ _ _ _ (arc _ _ _) (cross _ _ 1 _))
    · intro x y z h k
      rw [← W.straight_comp o x y z]
      exact comp _ _ _ _ _ h k
  rw [← W.reconstruct o f]
  exact comp _ _ _ _ _ (straight _ _) (cross _ _ _ _)

theorem room_paths
    (B : ∀ (x y : Room m r), (point x.base ⟶ point y.base) → Prop)
    (cross : ∀ x y (a : Room.From x y), B x y (RootSpace.jump (Room.transfer a)))
    (arc : ∀ x y (p : Path x y), B x y ((bridge m r).arc p))
    (comp : ∀ x y z f g, B x y f → B y z g → B x z (f ≫ g))
    (x y : Room m r) (f : point x.base ⟶ point y.base) : B x y f :=
  room_induction (windows m r) (origin m r) B
    (fun x y g e => cross x y ⟨g,e⟩) arc comp x y f

theorem path_mark {x y : Room m r} (a : Room.From x y) :
    pathEquiv x y (RootSpace.jump (Room.transfer a)) = a.val :=
  (bridge m r).relative_cross (x:=x) (y:=y) (g:=a.val) a.property

theorem path_arc {x y : Room m r} (p : Path x y) :
    pathEquiv x y ((bridge m r).arc p) = 1 :=
  (bridge m r).relative_path p

theorem one_transfer (x : Room m r) :
    Room.transfer (Room.one x) = 𝟙 _ := by
  rw [Room.transfer,Room.exchange_one,Category.id_comp,Groupoid.inv_eq_inv,IsIso.inv_hom_id]

end Sew

end LeanK6.Divisibility.RootAlgebra
end
